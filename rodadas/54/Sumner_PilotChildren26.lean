import Sumner_PilotChildren25

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg967 : Universal (edge g967) 10 :=
  by_window ([g967p0, g967p4] : List (Rule (edge g967))).get 10 0 5 (by decide) (by decide)

def g964p3 : Rule (edge g964) :=
  labelled_rule g964 g967 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg967) (by exact @boundg10) (by decide) (by decide)

def g970 : Edges 8 := [(0,1), (1,5), (2,1), (2,3), (2,4), (6,0), (7,6)]

def g971 : Edges 8 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,1), (6,7)]

noncomputable def middle234grade : Fin 8 → ℕ := ([0, 0, 0, 0, 0, 0, 5, 0]).get

theorem middle234 : PortOrder.Middle (edge g971) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g971) middle234grade 11 4 5 {6}
    [(0,6,false,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (7,6,true,0), (5,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g971) (edge g2) middle234grade {6} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g972 : Edges 6 := [(1,2), (1,3), (4,0), (5,4)]

theorem boundg972 : Universal (edge g972) 6 :=
  combine_pieces g972 g42 g122 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2]).get
    4 3 (by exact @boundg42) (by exact @boundg122) (by decide) (by decide)

def g970p1 : Rule (edge g970) :=
  labelled_rule g970 g972 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5]).get
    6 1 (by exact @boundg972) (by exact @boundg2) (by decide) (by decide)

def g970p2 : Rule (edge g970) :=
  labelled_rule g970 g10 g966 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg10) (by exact @boundg966) (by decide) (by decide)

def g970p3 : Rule (edge g970) :=
  labelled_rule g970 g968 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg968) (by exact @boundg10) (by decide) (by decide)

theorem boundg970 : Universal (edge g970) 11 :=
  ScoreSeed.by_scores ([g970p1, g970p2, g970p3] : List (Rule (edge g970))).get 11 5 6 (by decide) (PortOrder.turn_middle (D:=edge g970) (E:=edge g971) (by decide) middle234 (by decide))

def g964p5 : Rule (edge g964) :=
  labelled_rule g964 g10 g970 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg10) (by exact @boundg970) (by decide) (by decide)

theorem boundg964 : Universal (edge g964) 12 :=
  ScoreSeed.by_scores ([g964p1, g964p2, g964p3, g964p5] : List (Rule (edge g964))).get 12 5 6 (by decide) middle233

def g960p3 : Rule (edge g960) :=
  labelled_rule g960 g964 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg964) (by exact @boundg10) (by decide) (by decide)

def g973 : Edges 9 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5), (7,0), (8,7)]

def g974 : Edges 9 := [(0,7), (1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,8)]

noncomputable def middle235grade : Fin 9 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 6, 0]).get

theorem middle235 : PortOrder.Middle (edge g974) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g974) middle235grade 13 5 6 {7}
    [(0,7,false,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (8,7,true,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g974) (edge g2) middle235grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g975 : Edges 7 := [(1,2), (1,3), (1,4), (5,0), (6,5)]

theorem boundg975 : Universal (edge g975) 7 :=
  combine_pieces g975 g49 g122 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2]).get
    6 3 (by exact @boundg49) (by exact @boundg122) (by decide) (by decide)

def g973p1 : Rule (edge g973) :=
  labelled_rule g973 g975 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    7 1 (by exact @boundg975) (by exact @boundg2) (by decide) (by decide)

def g973p2 : Rule (edge g973) :=
  labelled_rule g973 g10 g962 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg962) (by decide) (by decide)

def g973p3 : Rule (edge g973) :=
  labelled_rule g973 g970 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @boundg970) (by exact @boundg10) (by decide) (by decide)

theorem boundg973 : Universal (edge g973) 13 :=
  ScoreSeed.by_scores ([g973p1, g973p2, g973p3] : List (Rule (edge g973))).get 13 6 7 (by decide) (PortOrder.turn_middle (D:=edge g973) (E:=edge g974) (by decide) middle235 (by decide))

def g960p6 : Rule (edge g960) :=
  labelled_rule g960 g10 g973 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg10) (by exact @boundg973) (by decide) (by decide)

theorem boundg960 : Universal (edge g960) 14 :=
  ScoreSeed.by_scores ([g960p1, g960p2, g960p3, g960p6] : List (Rule (edge g960))).get 14 6 7 (by decide) middle232

theorem boundg959 : Universal (edge g959) 17 :=
  combine_pieces g959 g960 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 7 (by exact @boundg960) (by exact @boundg4) (by decide) (by decide)

def g958p1 : Rule (edge g958) :=
  labelled_rule g958 g959 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 1 (by exact @boundg959) (by exact @boundg2) (by decide) (by decide)

def g976 : Edges 15 := [(0,1), (0,6), (1,5), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (14,13)]

def g977 : Edges 12 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0), (11,10)]

noncomputable def middle236grade : Fin 12 → ℕ := ([0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle236 : PortOrder.Middle (edge g977) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g977) middle236grade 18 8 9 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (10,0,false,0), (2,1,true,0), (11,10,false,0), (9,3,true,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g977) (edge g2) middle236grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g978 : Edges 10 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,3), (8,0), (9,8)]

theorem boundg978 : Universal (edge g978) 10 :=
  combine_pieces g978 g4 g963 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 5 (by exact @boundg4) (by exact @boundg963) (by decide) (by decide)

def g977p3 : Rule (edge g977) :=
  labelled_rule g977 g978 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    10 1 (by exact @boundg978) (by exact @boundg2) (by decide) (by decide)

def g979 : Edges 10 := [(0,1), (0,3), (1,2), (3,7), (8,0), (9,8)]

def g980 : Edges 7 := [(0,1), (0,3), (1,2), (3,4), (5,0), (6,5)]

def g980p0 : Rule (edge g980) :=
  labelled_rule g980 g14 g54 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg14) (by exact @boundg54) (by decide) (by decide)

def g980p5 : Rule (edge g980) :=
  labelled_rule g980 g2 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0]).get
    1 5 (by exact @boundg2) (by exact @boundg57) (by decide) (by decide)

def g980p6 : Rule (edge g980) :=
  labelled_rule g980 g10 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ())]).get
    0 7 (by exact @boundg10) (by exact @boundg55) (by decide) (by decide)

theorem boundg980 : Universal (edge g980) 8 :=
  by_window ([g980p0, g980p5, g980p6] : List (Rule (edge g980))).get 8 0 4 (by decide) (by decide)

theorem boundg979 : Universal (edge g979) 10 :=
  combine_pieces g979 g980 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg980) (by exact @boundg7) (by decide) (by decide)

def g977p4 : Rule (edge g977) :=
  labelled_rule g977 g2 g979 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg979) (by decide) (by decide)

def g981 : Edges 11 := [(0,1), (0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0), (10,9)]

noncomputable def middle237grade : Fin 11 → ℕ := ([0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle237 : PortOrder.Middle (edge g981) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g981) middle237grade 16 7 8 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (0,2,false,0), (1,0,true,0), (9,0,false,0), (10,9,false,0), (8,2,true,0), (7,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g981) (edge g2) middle237grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g982 : Edges 9 := [(0,1), (2,3), (2,4), (2,5), (6,2), (7,0), (8,7)]

theorem boundg982 : Universal (edge g982) 9 :=
  combine_pieces g982 g4 g729 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3]).get
    7 4 (by exact @boundg4) (by exact @boundg729) (by decide) (by decide)

def g981p2 : Rule (edge g981) :=
  labelled_rule g981 g982 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    9 1 (by exact @boundg982) (by exact @boundg2) (by decide) (by decide)

def g983 : Edges 9 := [(0,1), (0,2), (2,6), (7,0), (8,7)]

def g984 : Edges 6 := [(0,1), (0,2), (2,3), (4,0), (5,4)]

def g984p0 : Rule (edge g984) :=
  labelled_rule g984 g14 g62 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg14) (by exact @boundg62) (by decide) (by decide)

def g984p4 : Rule (edge g984) :=
  labelled_rule g984 g2 g497 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg497) (by decide) (by decide)

def g984p5 : Rule (edge g984) :=
  labelled_rule g984 g10 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg10) (by exact @boundg56) (by decide) (by decide)

theorem boundg984 : Universal (edge g984) 6 :=
  by_window ([g984p0, g984p4, g984p5] : List (Rule (edge g984))).get 6 0 3 (by decide) (by decide)

theorem boundg983 : Universal (edge g983) 9 :=
  combine_pieces g983 g984 g7 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5]).get
    6 3 (by exact @boundg984) (by exact @boundg7) (by decide) (by decide)

def g981p3 : Rule (edge g981) :=
  labelled_rule g981 g2 g983 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg2) (by exact @boundg983) (by decide) (by decide)

def g981p1 : Rule (edge g981) :=
  labelled_rule g981 g960 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg960) (by exact @boundg10) (by decide) (by decide)

def g985 : Edges 10 := [(0,1), (0,2), (2,7), (3,2), (3,4), (3,5), (3,6), (8,0), (9,8)]

noncomputable def middle238grade : Fin 10 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle238 : PortOrder.Middle (edge g985) 15 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g985) middle238grade 15 7 8 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (0,2,false,0), (8,0,false,0), (9,8,false,0), (1,0,true,0), (7,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g985) (edge g2) middle238grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g986 : Edges 8 := [(0,1), (2,3), (2,4), (2,5), (6,0), (7,6)]

theorem boundg986 : Universal (edge g986) 8 :=
  combine_pieces g986 g49 g729 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3]).get
    6 4 (by exact @boundg49) (by exact @boundg729) (by decide) (by decide)

def g985p2 : Rule (edge g985) :=
  labelled_rule g985 g986 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7]).get
    8 1 (by exact @boundg986) (by exact @boundg2) (by decide) (by decide)

def g985p3 : Rule (edge g985) :=
  labelled_rule g985 g10 g983 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg10) (by exact @boundg983) (by decide) (by decide)

def g985p1 : Rule (edge g985) :=
  labelled_rule g985 g973 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 0 (by exact @boundg973) (by exact @boundg10) (by decide) (by decide)

theorem boundg985 : Universal (edge g985) 15 :=
  ScoreSeed.by_scores ([g985p2, g985p3, g985p1] : List (Rule (edge g985))).get 15 7 8 (by decide) middle238

def g981p7 : Rule (edge g981) :=
  labelled_rule g981 g10 g985 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @boundg10) (by exact @boundg985) (by decide) (by decide)

theorem boundg981 : Universal (edge g981) 16 :=
  ScoreSeed.by_scores ([g981p2, g981p3, g981p1, g981p7] : List (Rule (edge g981))).get 16 7 8 (by decide) middle237

def g977p2 : Rule (edge g977) :=
  labelled_rule g977 g981 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg981) (by exact @boundg10) (by decide) (by decide)

def g987 : Edges 11 := [(0,1), (0,3), (1,2), (3,8), (4,3), (4,5), (4,6), (4,7), (9,0), (10,9)]

noncomputable def middle239grade : Fin 11 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle239 : PortOrder.Middle (edge g987) 17 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g987) middle239grade 17 8 9 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (9,0,false,0), (10,9,false,0), (2,1,true,0), (8,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g987) (edge g2) middle239grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g988 : Edges 9 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,0), (8,7)]

theorem boundg988 : Universal (edge g988) 9 :=
  combine_pieces g988 g49 g963 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4]).get
    6 5 (by exact @boundg49) (by exact @boundg963) (by decide) (by decide)

def g987p3 : Rule (edge g987) :=
  labelled_rule g987 g988 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    9 1 (by exact @boundg988) (by exact @boundg2) (by decide) (by decide)

def g987p4 : Rule (edge g987) :=
  labelled_rule g987 g10 g979 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg10) (by exact @boundg979) (by decide) (by decide)

def g987p2 : Rule (edge g987) :=
  labelled_rule g987 g985 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 0 (by exact @boundg985) (by exact @boundg10) (by decide) (by decide)

theorem boundg987 : Universal (edge g987) 17 :=
  ScoreSeed.by_scores ([g987p3, g987p4, g987p2] : List (Rule (edge g987))).get 17 8 9 (by decide) middle239

def g977p8 : Rule (edge g977) :=
  labelled_rule g977 g10 g987 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 17 (by exact @boundg10) (by exact @boundg987) (by decide) (by decide)

theorem boundg977 : Universal (edge g977) 18 :=
  ScoreSeed.by_scores ([g977p3, g977p4, g977p2, g977p8] : List (Rule (edge g977))).get 18 8 9 (by decide) middle236

theorem boundg976 : Universal (edge g976) 18 :=
  combine_pieces g976 g977 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 3 (by exact @boundg977) (by exact @boundg7) (by decide) (by decide)

def g958p2 : Rule (edge g958) :=
  labelled_rule g958 g2 g976 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 18 (by exact @boundg2) (by exact @boundg976) (by decide) (by decide)

def g989 : Edges 16 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0), (15,14)]

noncomputable def middle240grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle240 : PortOrder.Middle (edge g989) 26 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g989) middle240grade 26 11 14 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (0,7,false,0), (13,7,true,0), (1,0,true,0), (14,0,false,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (15,14,false,0), (6,1,true,0), (5,2,false,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g989) (edge g2) middle240grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g990 : Edges 14 := [(0,5), (1,2), (1,3), (4,1), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,12)]

theorem boundg990 : Universal (edge g990) 15 :=
  combine_pieces g990 g960 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 5 (by exact @boundg960) (by exact @boundg18) (by decide) (by decide)

def g989p1 : Rule (edge g989) :=
  labelled_rule g989 g990 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 1 (by exact @boundg990) (by exact @boundg2) (by decide) (by decide)

def g991 : Edges 14 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,11), (12,0), (13,12)]

def g992 : Edges 11 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,8), (9,0), (10,9)]

noncomputable def middle241grade : Fin 11 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle241 : PortOrder.Middle (edge g992) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g992) middle241grade 15 6 7 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (9,0,false,0), (3,2,true,0), (4,2,true,0), (8,7,true,0), (10,9,false,0), (6,1,true,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g992) (edge g2) middle241grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g992p0 : Rule (edge g992) :=
  labelled_rule g992 g14 g78 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 8 (by exact @boundg14) (by exact @boundg78) (by decide) (by decide)

def g993 : Edges 9 := [(0,5), (1,2), (1,3), (4,1), (5,6), (7,0), (8,7)]

theorem boundg993 : Universal (edge g993) 9 :=
  combine_pieces g993 g18 g963 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4]).get
    5 5 (by exact @boundg18) (by exact @boundg963) (by decide) (by decide)

def g992p1 : Rule (edge g992) :=
  labelled_rule g992 g993 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 1 (by exact @boundg993) (by exact @boundg2) (by decide) (by decide)

def g994 : Edges 9 := [(0,1), (0,5), (1,4), (5,6), (7,0), (8,7)]

theorem boundg994 : Universal (edge g994) 9 :=
  combine_pieces g994 g980 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg980) (by exact @boundg8) (by decide) (by decide)

def g992p2 : Rule (edge g992) :=
  labelled_rule g992 g2 g994 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg2) (by exact @boundg994) (by decide) (by decide)

def g995 : Edges 10 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,7), (8,0), (9,8)]

def g995p0 : Rule (edge g995) :=
  labelled_rule g995 g14 g85 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg14) (by exact @boundg85) (by decide) (by decide)

def g996 : Edges 9 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,6), (7,0), (8,7)]

def g996p0 : Rule (edge g996) :=
  labelled_rule g996 g14 g87 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg14) (by exact @boundg87) (by decide) (by decide)

def g997 : Edges 8 := [(0,1), (0,4), (1,3), (4,5), (6,0), (7,6)]

theorem boundg997 : Universal (edge g997) 8 :=
  combine_pieces g997 g980 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg980) (by exact @boundg2) (by decide) (by decide)

def g996p2 : Rule (edge g996) :=
  labelled_rule g996 g10 g997 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg997) (by decide) (by decide)

theorem boundg996 : Universal (edge g996) 12 :=
  by_window ([g996p0, g996p2] : List (Rule (edge g996))).get 12 0 6 (by decide) (by decide)

def g995p4 : Rule (edge g995) :=
  labelled_rule g995 g10 g996 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg10) (by exact @boundg996) (by decide) (by decide)

theorem boundg995 : Universal (edge g995) 14 :=
  by_window ([g995p0, g995p4] : List (Rule (edge g995))).get 14 0 7 (by decide) (by decide)

def g992p3 : Rule (edge g992) :=
  labelled_rule g992 g995 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg995) (by exact @boundg10) (by decide) (by decide)

def g998 : Edges 10 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,7), (8,0), (9,8)]

def g998p0 : Rule (edge g998) :=
  labelled_rule g998 g14 g90 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg14) (by exact @boundg90) (by decide) (by decide)

def g998p2 : Rule (edge g998) :=
  labelled_rule g998 g10 g994 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg10) (by exact @boundg994) (by decide) (by decide)

theorem boundg998 : Universal (edge g998) 14 :=
  by_window ([g998p0, g998p2] : List (Rule (edge g998))).get 14 0 7 (by decide) (by decide)

def g992p5 : Rule (edge g992) :=
  labelled_rule g992 g10 g998 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg10) (by exact @boundg998) (by decide) (by decide)

theorem boundg992 : Universal (edge g992) 15 :=
  ScoreSeed.by_scores ([g992p0, g992p1, g992p2, g992p3, g992p5] : List (Rule (edge g992))).get 15 6 7 (by decide) middle241

theorem boundg991 : Universal (edge g991) 15 :=
  combine_pieces g991 g992 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10]).get
    15 3 (by exact @boundg992) (by exact @boundg7) (by decide) (by decide)

def g989p8 : Rule (edge g989) :=
  labelled_rule g989 g2 g991 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 15 (by exact @boundg2) (by exact @boundg991) (by decide) (by decide)

def g999 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (14,13)]

noncomputable def middle242grade : Fin 15 → ℕ := ([0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle242 : PortOrder.Middle (edge g999) 22 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g999) middle242grade 22 8 11 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (3,2,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (13,0,false,0), (12,6,true,0), (14,13,false,0), (4,2,false,0), (5,1,true,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g999) (edge g2) middle242grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g999p0 : Rule (edge g999) :=
  labelled_rule g999 g14 g92 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1]).get
    2 12 (by exact @boundg14) (by exact @boundg92) (by decide) (by decide)

def g1000 : Edges 13 := [(0,4), (1,2), (3,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,11)]

theorem boundg1000 : Universal (edge g1000) 14 :=
  combine_pieces g1000 g960 g30 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg960) (by exact @boundg30) (by decide) (by decide)

def g999p1 : Rule (edge g999) :=
  labelled_rule g999 g1000 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 1 (by exact @boundg1000) (by exact @boundg2) (by decide) (by decide)

def g1001 : Edges 13 := [(0,1), (0,4), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,11)]

theorem boundg1001 : Universal (edge g1001) 18 :=
  combine_pieces g1001 g977 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 1 (by exact @boundg977) (by exact @boundg2) (by decide) (by decide)

def g999p2 : Rule (edge g999) :=
  labelled_rule g999 g2 g1001 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 18 (by exact @boundg2) (by exact @boundg1001) (by decide) (by decide)

def g1002 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,12)]

noncomputable def middle243grade : Fin 14 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle243 : PortOrder.Middle (edge g1002) 21 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1002) middle243grade 21 8 10 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (12,0,false,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (3,2,false,0), (11,5,true,0), (13,12,false,0), (4,1,true,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1002) (edge g2) middle243grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1002p0 : Rule (edge g1002) :=
  labelled_rule g1002 g14 g98 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 11 (by exact @boundg14) (by exact @boundg98) (by decide) (by decide)

def g1003 : Edges 12 := [(0,1), (1,4), (2,1), (3,2), (5,6), (5,7), (5,8), (9,5), (10,0), (11,10)]

def g1004 : Edges 7 := [(0,1), (1,4), (2,1), (3,2), (5,0), (6,5)]

def g1004p0 : Rule (edge g1004) :=
  labelled_rule g1004 g14 g32 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg14) (by exact @boundg32) (by decide) (by decide)

def g1004p2 : Rule (edge g1004) :=
  labelled_rule g1004 g2 g963 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg963) (by decide) (by decide)

def g1005 : Edges 6 := [(0,1), (1,3), (2,1), (4,0), (5,4)]

def g1005p0 : Rule (edge g1005) :=
  labelled_rule g1005 g14 g23 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg14) (by exact @boundg23) (by decide) (by decide)

def g1005p2 : Rule (edge g1005) :=
  labelled_rule g1005 g10 g963 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg963) (by decide) (by decide)

theorem boundg1005 : Universal (edge g1005) 7 :=
  by_window ([g1005p0, g1005p2] : List (Rule (edge g1005))).get 7 0 3 (by decide) (by decide)

def g1004p3 : Rule (edge g1004) :=
  labelled_rule g1004 g10 g1005 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg10) (by exact @boundg1005) (by decide) (by decide)

theorem boundg1004 : Universal (edge g1004) 8 :=
  by_window ([g1004p0, g1004p2, g1004p3] : List (Rule (edge g1004))).get 8 0 4 (by decide) (by decide)

theorem boundg1003 : Universal (edge g1003) 13 :=
  combine_pieces g1003 g4 g1004 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6]).get
    7 8 (by exact @boundg4) (by exact @boundg1004) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
