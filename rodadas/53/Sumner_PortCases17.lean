import Sumner_PortCases16

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g910 : Edges 9 := [(0,1), (2,0), (3,4), (3,5), (3,6), (3,7)]

theorem boundg910 : Universal (edge g910) 9 :=
  combine_pieces g910 g84 g521 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    8 4 (by exact @boundg84) (by exact @boundg521) (by decide) (by decide)

def g909p0 : Rule (edge g909) :=
  labelled_rule g909 g910 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8]).get
    9 1 (by exact @boundg910) (by exact @boundg37) (by decide) (by decide)

def g911 : Edges 10 := [(0,8), (1,0), (1,2), (3,1), (9,0)]

theorem boundg911 : Universal (edge g911) 10 :=
  combine_pieces g911 g520 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5]).get
    7 4 (by exact @boundg520) (by exact @boundg2) (by decide) (by decide)

def g909p4 : Rule (edge g909) :=
  labelled_rule g909 g1 g911 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg911) (by decide) (by decide)

def g912 : Edges 10 := [(0,8), (1,0), (2,1), (3,0), (3,4), (3,5), (3,6), (3,7), (9,0)]

def g913 : Edges 10 := [(0,1), (0,3), (0,9), (1,2), (4,3), (5,3), (6,3), (7,3), (8,0)]

noncomputable def middle130grade : Fin 10 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle130 : PortOrder.Middle (edge g913) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g913) middle130grade 15 6 7 {1}
    [(0,1,false,0), (3,0,true,0), (9,0,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (7,3,false,0), (2,1,true,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g913) (edge g37) middle130grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g914 : Edges 8 := [(1,0), (2,3), (2,4), (2,5), (2,6)]

theorem boundg914 : Universal (edge g914) 8 :=
  combine_pieces g914 g84 g353 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2]).get
    8 3 (by exact @boundg84) (by exact @boundg353) (by decide) (by decide)

def g912p0 : Rule (edge g912) :=
  labelled_rule g912 g914 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7]).get
    8 1 (by exact @boundg914) (by exact @boundg37) (by decide) (by decide)

def g915 : Edges 9 := [(0,7), (1,0), (2,1), (8,0)]

theorem boundg915 : Universal (edge g915) 9 :=
  combine_pieces g915 g495 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4]).get
    5 4 (by exact @boundg495) (by exact @boundg2) (by decide) (by decide)

def g912p3 : Rule (edge g912) :=
  labelled_rule g912 g1 g915 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg1) (by exact @boundg915) (by decide) (by decide)

def g916 : Edges 9 := [(0,7), (1,0), (2,1), (3,0), (3,4), (3,5), (3,6), (8,0)]

def g917 : Edges 9 := [(0,1), (0,3), (0,8), (1,2), (4,3), (5,3), (6,3), (7,0)]

noncomputable def middle131grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle131 : PortOrder.Middle (edge g917) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g917) middle131grade 13 5 6 {1}
    [(0,1,false,0), (3,0,true,0), (8,0,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (2,1,true,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g917) (edge g37) middle131grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g918 : Edges 7 := [(1,0), (2,3), (2,4), (2,5)]

theorem boundg918 : Universal (edge g918) 7 :=
  combine_pieces g918 g77 g353 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2]).get
    6 3 (by exact @boundg77) (by exact @boundg353) (by decide) (by decide)

def g916p0 : Rule (edge g916) :=
  labelled_rule g916 g918 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6]).get
    7 1 (by exact @boundg918) (by exact @boundg37) (by decide) (by decide)

def g919 : Edges 8 := [(0,6), (1,0), (2,1), (7,0)]

theorem boundg919 : Universal (edge g919) 8 :=
  combine_pieces g919 g495 g25 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg495) (by exact @boundg25) (by decide) (by decide)

def g916p3 : Rule (edge g916) :=
  labelled_rule g916 g1 g919 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg919) (by decide) (by decide)

def g920 : Edges 8 := [(0,6), (1,0), (2,1), (3,0), (3,4), (3,5), (7,0)]

def g921 : Edges 8 := [(0,1), (0,3), (0,7), (1,2), (4,3), (5,3), (6,0)]

noncomputable def middle132grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle132 : PortOrder.Middle (edge g921) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g921) middle132grade 11 4 5 {1}
    [(0,1,false,0), (3,0,true,0), (7,0,true,0), (4,3,false,0), (5,3,false,0), (2,1,true,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g921) (edge g37) middle132grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g922 : Edges 6 := [(1,0), (2,3), (2,4)]

theorem boundg922 : Universal (edge g922) 6 :=
  combine_pieces g922 g5 g353 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inr 2]).get
    4 3 (by exact @boundg5) (by exact @boundg353) (by decide) (by decide)

def g920p0 : Rule (edge g920) :=
  labelled_rule g920 g922 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5]).get
    6 1 (by exact @boundg922) (by exact @boundg37) (by decide) (by decide)

def g923 : Edges 7 := [(0,5), (1,0), (2,1), (6,0)]

theorem boundg923 : Universal (edge g923) 7 :=
  combine_pieces g923 g495 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4]).get
    5 2 (by exact @boundg495) (by exact @boundg9) (by decide) (by decide)

def g920p3 : Rule (edge g920) :=
  labelled_rule g920 g1 g923 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg923) (by decide) (by decide)

def g924 : Edges 7 := [(0,5), (1,0), (2,1), (3,0), (3,4), (6,0)]

noncomputable def middle133grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle133 : PortOrder.Middle (edge g924) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g924) middle133grade 9 4 4 {0}
    [(1,0,false,0), (3,0,false,0), (6,0,false,0), (4,3,true,0), (2,1,false,0), (5,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g924) (edge g37) middle133grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g925 : Edges 5 := [(1,0), (2,3)]

theorem boundg925 : Universal (edge g925) 5 :=
  combine_pieces g925 g7 g295 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2]).get
    2 3 (by exact @boundg7) (by exact @boundg295) (by decide) (by decide)

def g924p0 : Rule (edge g924) :=
  labelled_rule g924 g925 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4]).get
    5 1 (by exact @boundg925) (by exact @boundg37) (by decide) (by decide)

def g924p1 : Rule (edge g924) :=
  labelled_rule g924 g37 g522 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg37) (by exact @boundg522) (by decide) (by decide)

def g926 : Edges 6 := [(0,4), (1,0), (2,0), (2,3), (5,0)]

def g927 : Edges 4 := [(1,2)]

theorem boundg927 : Universal (edge g927) 4 :=
  combine_pieces g927 g37 g295 ([.inl 0, .inr 0, .inr 1, .inr 2]).get
    1 3 (by exact @boundg37) (by exact @boundg295) (by decide) (by decide)

def g926p0 : Rule (edge g926) :=
  labelled_rule g926 g927 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inl 3]).get
    4 1 (by exact @boundg927) (by exact @boundg37) (by decide) (by decide)

def g928 : Edges 5 := [(0,3), (1,0), (2,0), (4,0)]

def g928p0 : Rule (edge g928) :=
  labelled_rule g928 g25 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0), .inl 2]).get
    3 1 (by exact @boundg25) (by exact @boundg37) (by decide) (by decide)

theorem boundg928 : Universal (edge g928) 7 :=
  by_window ([g928p0] : List (Rule (edge g928))).get 7 3 1 (by decide) (by decide)

def g926p3 : Rule (edge g926) :=
  labelled_rule g926 g928 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    7 0 (by exact @boundg928) (by exact @boundg1) (by decide) (by decide)

theorem boundg926 : Universal (edge g926) 8 :=
  by_window ([g926p0, g926p3] : List (Rule (edge g926))).get 8 4 0 (by decide) (by decide)

def g924p2 : Rule (edge g924) :=
  labelled_rule g924 g1 g926 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg1) (by exact @boundg926) (by decide) (by decide)

def g924p4 : Rule (edge g924) :=
  labelled_rule g924 g497 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    8 0 (by exact @boundg497) (by exact @boundg1) (by decide) (by decide)

theorem boundg924 : Universal (edge g924) 9 :=
  ScoreSeed.by_scores ([g924p0, g924p1, g924p2, g924p4] : List (Rule (edge g924))).get 9 4 4 (by decide) middle133

def g920p4 : Rule (edge g920) :=
  labelled_rule g920 g924 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg924) (by exact @boundg1) (by decide) (by decide)

theorem boundg920 : Universal (edge g920) 11 :=
  ScoreSeed.by_scores ([g920p0, g920p3, g920p4] : List (Rule (edge g920))).get 11 5 6 (by decide) (PortOrder.turn_middle (D:=edge g920) (E:=edge g921) (by decide) middle132 (by decide))

def g916p4 : Rule (edge g916) :=
  labelled_rule g916 g920 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @boundg920) (by exact @boundg1) (by decide) (by decide)

theorem boundg916 : Universal (edge g916) 13 :=
  ScoreSeed.by_scores ([g916p0, g916p3, g916p4] : List (Rule (edge g916))).get 13 6 7 (by decide) (PortOrder.turn_middle (D:=edge g916) (E:=edge g917) (by decide) middle131 (by decide))

def g912p4 : Rule (edge g912) :=
  labelled_rule g912 g916 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 0 (by exact @boundg916) (by exact @boundg1) (by decide) (by decide)

theorem boundg912 : Universal (edge g912) 15 :=
  ScoreSeed.by_scores ([g912p0, g912p3, g912p4] : List (Rule (edge g912))).get 15 7 8 (by decide) (PortOrder.turn_middle (D:=edge g912) (E:=edge g913) (by decide) middle130 (by decide))

def g909p2 : Rule (edge g909) :=
  labelled_rule g909 g912 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 0 (by exact @boundg912) (by exact @boundg1) (by decide) (by decide)

theorem boundg909 : Universal (edge g909) 17 :=
  ScoreSeed.by_scores ([g909p0, g909p4, g909p2] : List (Rule (edge g909))).get 17 8 9 (by decide) middle129

theorem boundg908 : Universal (edge g908) 17 :=
  combine_pieces g908 g909 g2 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 4 (by exact @boundg909) (by exact @boundg2) (by decide) (by decide)

def g893p2 : Rule (edge g893) :=
  labelled_rule g893 g908 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg908) (by exact @boundg1) (by decide) (by decide)

def g929 : Edges 15 := [(0,13), (1,0), (1,2), (1,6), (3,2), (4,2), (5,2), (7,1), (8,0), (8,9), (8,10), (8,11), (8,12), (14,0)]

noncomputable def middle134grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0]).get

theorem middle134 : PortOrder.Middle (edge g929) 25 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g929) middle134grade 25 10 13 {8}
    [(0,8,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (1,0,false,0), (14,0,false,0), (2,1,true,0), (6,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (12,8,true,0), (13,0,true,0), (7,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g929) (edge g37) middle134grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g930 : Edges 13 := [(0,11), (2,1), (3,1), (4,1), (6,0), (6,7), (6,8), (6,9), (6,10), (12,0)]

theorem boundg930 : Universal (edge g930) 14 :=
  combine_pieces g930 g903 g900 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 6 (by exact @boundg903) (by exact @boundg900) (by decide) (by decide)

def g929p1 : Rule (edge g929) :=
  labelled_rule g929 g37 g930 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg37) (by exact @boundg930) (by decide) (by decide)

def g931 : Edges 13 := [(0,1), (0,5), (2,1), (3,1), (4,1), (6,0), (7,8), (7,9), (7,10), (7,11)]

theorem boundg931 : Universal (edge g931) 15 :=
  combine_pieces g931 g898 g895 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 8 (by exact @boundg898) (by exact @boundg895) (by decide) (by decide)

def g929p0 : Rule (edge g929) :=
  labelled_rule g929 g931 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12]).get
    15 1 (by exact @boundg931) (by exact @boundg37) (by decide) (by decide)

def g932 : Edges 14 := [(0,12), (1,0), (1,5), (6,1), (7,0), (7,8), (7,9), (7,10), (7,11), (13,0)]

theorem boundg932 : Universal (edge g932) 17 :=
  combine_pieces g932 g909 g25 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 3 (by exact @boundg909) (by exact @boundg25) (by decide) (by decide)

def g929p2 : Rule (edge g929) :=
  labelled_rule g929 g932 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    17 0 (by exact @boundg932) (by exact @boundg1) (by decide) (by decide)

def g933 : Edges 14 := [(0,12), (1,0), (1,2), (1,5), (3,2), (4,2), (6,1), (7,0), (7,8), (7,9), (7,10), (7,11), (13,0)]

noncomputable def middle135grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0]).get

theorem middle135 : PortOrder.Middle (edge g933) 23 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g933) middle135grade 23 10 12 {7}
    [(0,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (1,0,false,0), (13,0,false,0), (2,1,true,0), (5,1,true,0), (3,2,false,0), (4,2,false,0), (11,7,true,0), (12,0,true,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g933) (edge g37) middle135grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g934 : Edges 13 := [(0,11), (1,0), (1,2), (1,5), (3,2), (4,2), (6,1), (12,0)]

def g935 : Edges 9 := [(0,7), (1,0), (1,2), (1,5), (3,2), (4,2), (6,1), (8,0)]

noncomputable def middle136grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle136 : PortOrder.Middle (edge g935) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g935) middle136grade 13 5 6 {1}
    [(0,1,true,0), (2,1,true,0), (5,1,true,0), (7,0,true,0), (3,2,false,0), (4,2,false,0), (8,0,false,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g935) (edge g37) middle136grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g936 : Edges 7 := [(0,5), (2,1), (3,1), (6,0)]

theorem boundg936 : Universal (edge g936) 7 :=
  combine_pieces g936 g14 g313 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3]).get
    4 4 (by exact @boundg14) (by exact @boundg313) (by decide) (by decide)

def g935p1 : Rule (edge g935) :=
  labelled_rule g935 g37 g936 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg37) (by exact @boundg936) (by decide) (by decide)

def g937 : Edges 8 := [(0,6), (1,0), (1,4), (5,1), (7,0)]

theorem boundg937 : Universal (edge g937) 8 :=
  combine_pieces g937 g520 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 2 (by exact @boundg520) (by exact @boundg9) (by decide) (by decide)

def g935p2 : Rule (edge g935) :=
  labelled_rule g935 g937 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg937) (by exact @boundg1) (by decide) (by decide)

def g938 : Edges 8 := [(0,6), (1,0), (1,2), (1,4), (3,2), (5,1), (7,0)]

noncomputable def middle137grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle137 : PortOrder.Middle (edge g938) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g938) middle137grade 10 4 5 {1}
    [(0,1,true,0), (2,1,true,0), (7,0,false,0), (3,2,false,0), (4,1,true,0), (6,0,true,0), (5,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g938) (edge g37) middle137grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g939 : Edges 6 := [(0,1), (0,3), (2,1), (4,0)]

theorem boundg939 : Universal (edge g939) 6 :=
  combine_pieces g939 g314 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    5 1 (by exact @boundg314) (by exact @boundg37) (by decide) (by decide)

def g938p0 : Rule (edge g938) :=
  labelled_rule g938 g939 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5]).get
    6 1 (by exact @boundg939) (by exact @boundg37) (by decide) (by decide)

def g940 : Edges 6 := [(0,4), (2,1), (5,0)]

theorem boundg940 : Universal (edge g940) 6 :=
  combine_pieces g940 g49 g353 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2]).get
    3 3 (by exact @boundg49) (by exact @boundg353) (by decide) (by decide)

def g938p1 : Rule (edge g938) :=
  labelled_rule g938 g37 g940 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg37) (by exact @boundg940) (by decide) (by decide)

def g941 : Edges 7 := [(0,5), (1,0), (1,3), (4,1), (6,0)]

theorem boundg941 : Universal (edge g941) 7 :=
  combine_pieces g941 g520 g37 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 1 (by exact @boundg520) (by exact @boundg37) (by decide) (by decide)

def g938p2 : Rule (edge g938) :=
  labelled_rule g938 g941 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg941) (by exact @boundg1) (by decide) (by decide)

def g942 : Edges 7 := [(0,5), (1,0), (1,2), (1,3), (4,1), (6,0)]

noncomputable def middle138grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle138 : PortOrder.Middle (edge g942) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g942) middle138grade 9 4 4 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,true,0), (5,0,true,0), (6,0,false,0), (4,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g942) (edge g37) middle138grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g943 : Edges 5 := [(0,1), (0,2), (3,0)]

theorem boundg943 : Universal (edge g943) 5 :=
  combine_pieces g943 g56 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    5 1 (by exact @boundg56) (by exact @boundg37) (by decide) (by decide)

def g942p0 : Rule (edge g942) :=
  labelled_rule g942 g943 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4]).get
    5 1 (by exact @boundg943) (by exact @boundg37) (by decide) (by decide)

def g944 : Edges 5 := [(0,3), (4,0)]

theorem boundg944 : Universal (edge g944) 5 :=
  combine_pieces g944 g49 g9 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2]).get
    3 2 (by exact @boundg49) (by exact @boundg9) (by decide) (by decide)

def g942p1 : Rule (edge g942) :=
  labelled_rule g942 g37 g944 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg37) (by exact @boundg944) (by decide) (by decide)

def g942p2 : Rule (edge g942) :=
  labelled_rule g942 g520 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg520) (by exact @boundg1) (by decide) (by decide)

def g942p4 : Rule (edge g942) :=
  labelled_rule g942 g1 g907 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg1) (by exact @boundg907) (by decide) (by decide)

theorem boundg942 : Universal (edge g942) 9 :=
  ScoreSeed.by_scores ([g942p0, g942p1, g942p2, g942p4] : List (Rule (edge g942))).get 9 4 4 (by decide) middle138

def g938p3 : Rule (edge g938) :=
  labelled_rule g938 g1 g942 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg1) (by exact @boundg942) (by decide) (by decide)

theorem boundg938 : Universal (edge g938) 10 :=
  ScoreSeed.by_scores ([g938p0, g938p1, g938p2, g938p3] : List (Rule (edge g938))).get 10 4 5 (by decide) middle137

def g935p3 : Rule (edge g935) :=
  labelled_rule g935 g1 g938 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg938) (by decide) (by decide)

theorem boundg935 : Universal (edge g935) 13 :=
  ScoreSeed.by_scores ([g935p1, g935p2, g935p3] : List (Rule (edge g935))).get 13 5 6 (by decide) middle136

theorem boundg934 : Universal (edge g934) 13 :=
  combine_pieces g934 g935 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8]).get
    13 4 (by exact @boundg935) (by exact @boundg2) (by decide) (by decide)

def g933p7 : Rule (edge g933) :=
  labelled_rule g933 g1 g934 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg1) (by exact @boundg934) (by decide) (by decide)

def g945 : Edges 12 := [(0,1), (0,4), (2,1), (3,1), (5,0), (6,7), (6,8), (6,9), (6,10)]

def g946 : Edges 7 := [(0,1), (0,4), (2,1), (3,1), (5,0)]

theorem boundg946 : Universal (edge g946) 8 :=
  combine_pieces g946 g901 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    8 1 (by exact @boundg901) (by exact @boundg37) (by decide) (by decide)

theorem boundg945 : Universal (edge g945) 13 :=
  combine_pieces g945 g84 g946 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6]).get
    8 8 (by exact @boundg84) (by exact @boundg946) (by decide) (by decide)

def g933p0 : Rule (edge g933) :=
  labelled_rule g933 g945 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inl 11]).get
    13 1 (by exact @boundg945) (by exact @boundg37) (by decide) (by decide)

def g947 : Edges 13 := [(0,11), (1,0), (1,4), (5,1), (6,0), (6,7), (6,8), (6,9), (6,10), (12,0)]

theorem boundg947 : Universal (edge g947) 17 :=
  combine_pieces g947 g909 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 2 (by exact @boundg909) (by exact @boundg9) (by decide) (by decide)

def g933p2 : Rule (edge g933) :=
  labelled_rule g933 g947 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 0 (by exact @boundg947) (by exact @boundg1) (by decide) (by decide)

theorem boundg933 : Universal (edge g933) 23 :=
  ScoreSeed.by_scores ([g933p7, g933p0, g933p2] : List (Rule (edge g933))).get 23 10 12 (by decide) middle135

def g929p3 : Rule (edge g929) :=
  labelled_rule g929 g1 g933 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 23 (by exact @boundg1) (by exact @boundg933) (by decide) (by decide)

theorem boundg929 : Universal (edge g929) 25 :=
  ScoreSeed.by_scores ([g929p1, g929p0, g929p2, g929p3] : List (Rule (edge g929))).get 25 10 13 (by decide) middle134

def g893p3 : Rule (edge g893) :=
  labelled_rule g893 g1 g929 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 25 (by exact @boundg1) (by exact @boundg929) (by decide) (by decide)

theorem case329255004 : Universal (edge g893) 30 :=
  PortOrder.balanced ([g893p0, g893p1, g893p2, g893p3] : List (Rule (edge g893))).get a75 (by decide) (by decide)

noncomputable def roles329255004 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 6 6 1) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 6)⟩, .inr ⟨(false,true),(1 : Fin 6)⟩, .inr ⟨(false,true),(2 : Fin 6)⟩, .inr ⟨(false,true),(3 : Fin 6)⟩, .inr ⟨(false,true),(4 : Fin 6)⟩, .inr ⟨(false,true),(5 : Fin 6)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(true,false),(0 : Fin 6)⟩, .inr ⟨(true,false),(1 : Fin 6)⟩, .inr ⟨(true,false),(2 : Fin 6)⟩, .inr ⟨(true,false),(3 : Fin 6)⟩, .inr ⟨(true,false),(4 : Fin 6)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(true,false),(5 : Fin 6)⟩]).get

noncomputable def record329255004 (body : ∀ p,Universal (edge ((PortOrder.forests g37 g894 g895 g37) p)) ((PortOrder.four 1 8 8 1) p)) : PortOrder.Rule (edge g893) :=
  PortOrder.labelled g893 (PortOrder.four 1 6 6 1) (PortOrder.four 1 8 8 1) (PortOrder.four 13 8 14 14) (PortOrder.forests g37 g894 g895 g37) body roles329255004 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g893.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g894 g895 g37) p)) (roles329255004 e.1) (roles329255004 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry329255004 : PortOrder.Entry where
  id := "c16-329255004"
  tree := g893
  left := 1
  right := 0
  size := (PortOrder.four 1 6 6 1)
  budget := (PortOrder.four 1 8 8 1)
  pieces := (PortOrder.forests g37 g894 g895 g37)
  marked := fun body => PortOrder.on_balanced_arc (record329255004 body) 1 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 13 8 14 14) p ≤ 14; decide)
  universal := by exact @case329255004

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch
