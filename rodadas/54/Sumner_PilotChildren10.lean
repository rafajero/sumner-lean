import Sumner_PilotChildren09

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g355 : Edges 7 := [(0,5), (0,6), (1,0), (1,2), (1,3), (4,1)]

noncomputable def middle90grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle90 : PortOrder.Middle (edge g355) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g355) middle90grade 9 4 4 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,true,0), (5,0,true,0), (6,0,true,0), (4,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g355) (edge g2) middle90grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g356 : Edges 5 := [(0,3), (0,4)]

theorem boundg356 : Universal (edge g356) 5 :=
  combine_pieces g356 g42 g8 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2]).get
    4 2 (by exact @boundg42) (by exact @boundg8) (by decide) (by decide)

def g355p1 : Rule (edge g355) :=
  labelled_rule g355 g2 g356 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg356) (by decide) (by decide)

def g355p0 : Rule (edge g355) :=
  labelled_rule g355 g18 g8 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1)]).get
    5 2 (by exact @boundg18) (by exact @boundg8) (by decide) (by decide)

def g357 : Edges 6 := [(0,4), (0,5), (1,0), (1,2), (3,1)]

def g357p0 : Rule (edge g357) :=
  labelled_rule g357 g30 g8 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1)]).get
    3 2 (by exact @boundg30) (by exact @boundg8) (by decide) (by decide)

def g358 : Edges 4 := [(0,2), (0,3)]

theorem boundg358 : Universal (edge g358) 4 :=
  combine_pieces g358 g42 g2 ([.inl 0, .inr 0, .inl 1, .inl 2]).get
    4 1 (by exact @boundg42) (by exact @boundg2) (by decide) (by decide)

def g357p1 : Rule (edge g357) :=
  labelled_rule g357 g2 g358 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg358) (by decide) (by decide)

theorem boundg357 : Universal (edge g357) 7 :=
  by_window ([g357p0, g357p1] : List (Rule (edge g357))).get 7 1 2 (by decide) (by decide)

def g355p2 : Rule (edge g355) :=
  labelled_rule g355 g357 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg357) (by exact @boundg10) (by decide) (by decide)

def g359 : Edges 6 := [(0,4), (0,5), (1,0), (1,2), (1,3)]

def g360 : Edges 5 := [(0,3), (0,4), (1,0), (1,2)]

theorem boundg360 : Universal (edge g360) 5 :=
  PortSmall.certified g360 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 2, 3, 1, 4]).get, ([0, 3, 4, 1, 2]).get, ([1, 0, 3, 2, 4]).get, ([1, 4, 0, 2, 3]).get, ([3, 2, 0, 1, 4]).get, ([3, 0, 2, 1, 4]).get, ([1, 0, 4, 2, 3]).get, ([2, 1, 4, 0, 3]).get] (by decide) (by decide) (by decide)

def g359p2 : Rule (edge g359) :=
  labelled_rule g359 g360 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg360) (by exact @boundg10) (by decide) (by decide)

def g359p0 : Rule (edge g359) :=
  labelled_rule g359 g42 g8 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1)]).get
    4 2 (by exact @boundg42) (by exact @boundg8) (by decide) (by decide)

theorem boundg359 : Universal (edge g359) 8 :=
  by_window ([g359p2, g359p0] : List (Rule (edge g359))).get 8 4 0 (by decide) (by decide)

def g355p4 : Rule (edge g355) :=
  labelled_rule g355 g10 g359 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg10) (by exact @boundg359) (by decide) (by decide)

theorem boundg355 : Universal (edge g355) 9 :=
  ScoreSeed.by_scores ([g355p1, g355p0, g355p2, g355p4] : List (Rule (edge g355))).get 9 4 4 (by decide) middle90

theorem boundg354 : Universal (edge g354) 9 :=
  combine_pieces g354 g355 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    9 2 (by exact @boundg355) (by exact @boundg9) (by decide) (by decide)

def g352p0 : Rule (edge g352) :=
  labelled_rule g352 g2 g354 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8)]).get
    1 9 (by exact @boundg2) (by exact @boundg354) (by decide) (by decide)

def g361 : Edges 8 := [(0,5), (1,2), (1,3), (4,1), (5,6), (7,0)]

theorem boundg361 : Universal (edge g361) 8 :=
  combine_pieces g361 g18 g11 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3]).get
    5 4 (by exact @boundg18) (by exact @boundg11) (by decide) (by decide)

def g352p1 : Rule (edge g352) :=
  labelled_rule g352 g361 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inr (.inl 1)]).get
    8 2 (by exact @boundg361) (by exact @boundg8) (by decide) (by decide)

def g362 : Edges 10 := [(0,1), (0,6), (1,5), (1,9), (2,1), (2,3), (4,2), (6,7), (8,0)]

def g363 : Edges 7 := [(0,4), (1,2), (3,1), (4,5), (6,0)]

theorem boundg363 : Universal (edge g363) 7 :=
  combine_pieces g363 g11 g30 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg11) (by exact @boundg30) (by decide) (by decide)

def g362p1 : Rule (edge g362) :=
  labelled_rule g362 g363 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inr (.inl 1)]).get
    7 2 (by exact @boundg363) (by exact @boundg8) (by decide) (by decide)

def g364 : Edges 9 := [(0,1), (0,5), (1,4), (1,8), (2,1), (3,2), (5,6), (7,0)]

def g365 : Edges 6 := [(0,3), (2,1), (3,4), (5,0)]

theorem boundg365 : Universal (edge g365) 6 :=
  combine_pieces g365 g11 g14 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg11) (by exact @boundg14) (by decide) (by decide)

def g364p1 : Rule (edge g364) :=
  labelled_rule g364 g365 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inr (.inl 1)]).get
    6 2 (by exact @boundg365) (by exact @boundg8) (by decide) (by decide)

def g366 : Edges 8 := [(0,1), (0,4), (1,7), (2,1), (3,2), (4,5), (6,0)]

noncomputable def middle91grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle91 : PortOrder.Middle (edge g366) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g366) middle91grade 10 4 5 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (3,2,false,0), (5,4,true,0), (6,0,false,0), (7,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g366) (edge g2) middle91grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g367 : Edges 6 := [(0,5), (1,0), (2,1), (3,4)]

theorem boundg367 : Universal (edge g367) 6 :=
  combine_pieces g367 g32 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3]).get
    4 2 (by exact @boundg32) (by exact @boundg9) (by decide) (by decide)

def g366p0 : Rule (edge g366) :=
  labelled_rule g366 g2 g367 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg367) (by decide) (by decide)

def g366p1 : Rule (edge g366) :=
  labelled_rule g366 g365 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0)]).get
    6 1 (by exact @boundg365) (by exact @boundg2) (by decide) (by decide)

def g368 : Edges 7 := [(0,1), (0,3), (1,6), (2,1), (3,4), (5,0)]

noncomputable def middle92grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle92 : PortOrder.Middle (edge g368) 8 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g368) middle92grade 8 3 4 {1}
    [(0,1,false,0), (2,1,false,0), (3,0,true,0), (4,3,true,0), (5,0,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g368) (edge g2) middle92grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g369 : Edges 5 := [(0,4), (1,0), (2,3)]

theorem boundg369 : Universal (edge g369) 5 :=
  combine_pieces g369 g23 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2]).get
    3 2 (by exact @boundg23) (by exact @boundg9) (by decide) (by decide)

def g368p0 : Rule (edge g368) :=
  labelled_rule g368 g2 g369 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg369) (by decide) (by decide)

def g368p1 : Rule (edge g368) :=
  labelled_rule g368 g107 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0)]).get
    5 1 (by exact @boundg107) (by exact @boundg2) (by decide) (by decide)

def g368p2 : Rule (edge g368) :=
  labelled_rule g368 g10 g347 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg10) (by exact @boundg347) (by decide) (by decide)

def g370 : Edges 6 := [(0,1), (0,3), (1,5), (2,1), (4,0)]

noncomputable def middle93grade : Fin 6 → ℕ := ([3, 0, 0, 0, 0, 0]).get

theorem middle93 : PortOrder.Middle (edge g370) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g370) middle93grade 7 3 3 {0}
    [(1,0,true,0), (3,0,true,0), (5,1,true,0), (2,1,false,0), (4,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g370) (edge g2) middle93grade {0} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g371 : Edges 4 := [(0,3), (1,0)]

theorem boundg371 : Universal (edge g371) 4 :=
  combine_pieces g371 g23 g2 ([.inl 0, .inl 1, .inr 0, .inl 2]).get
    3 1 (by exact @boundg23) (by exact @boundg2) (by decide) (by decide)

def g370p0 : Rule (edge g370) :=
  labelled_rule g370 g2 g371 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg371) (by decide) (by decide)

def g370p1 : Rule (edge g370) :=
  labelled_rule g370 g255 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0)]).get
    4 1 (by exact @boundg255) (by exact @boundg2) (by decide) (by decide)

def g370p2 : Rule (edge g370) :=
  labelled_rule g370 g10 g349 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg349) (by decide) (by decide)

def g370p3 : Rule (edge g370) :=
  labelled_rule g370 g338 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    5 0 (by exact @boundg338) (by exact @boundg10) (by decide) (by decide)

theorem boundg370 : Universal (edge g370) 7 :=
  ScoreSeed.by_scores ([g370p0, g370p1, g370p2, g370p3] : List (Rule (edge g370))).get 7 3 3 (by decide) middle93

def g368p4 : Rule (edge g368) :=
  labelled_rule g368 g370 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    7 0 (by exact @boundg370) (by exact @boundg10) (by decide) (by decide)

theorem boundg368 : Universal (edge g368) 8 :=
  ScoreSeed.by_scores ([g368p0, g368p1, g368p2, g368p4] : List (Rule (edge g368))).get 8 3 4 (by decide) middle92

def g366p3 : Rule (edge g366) :=
  labelled_rule g366 g10 g368 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg10) (by exact @boundg368) (by decide) (by decide)

def g372 : Edges 7 := [(0,1), (0,4), (1,6), (2,1), (3,2), (5,0)]

noncomputable def middle94grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle94 : PortOrder.Middle (edge g372) 8 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g372) middle94grade 8 3 4 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (3,2,false,0), (5,0,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g372) (edge g2) middle94grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g373 : Edges 5 := [(0,4), (1,0), (2,1)]

theorem boundg373 : Universal (edge g373) 5 :=
  combine_pieces g373 g32 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3]).get
    4 1 (by exact @boundg32) (by exact @boundg2) (by decide) (by decide)

def g372p0 : Rule (edge g372) :=
  labelled_rule g372 g2 g373 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg373) (by decide) (by decide)

def g374 : Edges 5 := [(0,3), (2,1), (4,0)]

theorem boundg374 : Universal (edge g374) 5 :=
  combine_pieces g374 g30 g14 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2]).get
    3 2 (by exact @boundg30) (by exact @boundg14) (by decide) (by decide)

def g372p1 : Rule (edge g372) :=
  labelled_rule g372 g374 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0)]).get
    5 1 (by exact @boundg374) (by exact @boundg2) (by decide) (by decide)

def g372p3 : Rule (edge g372) :=
  labelled_rule g372 g10 g370 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg10) (by exact @boundg370) (by decide) (by decide)

def g372p4 : Rule (edge g372) :=
  labelled_rule g372 g337 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    7 0 (by exact @boundg337) (by exact @boundg10) (by decide) (by decide)

theorem boundg372 : Universal (edge g372) 8 :=
  ScoreSeed.by_scores ([g372p0, g372p1, g372p3, g372p4] : List (Rule (edge g372))).get 8 3 4 (by decide) middle94

def g366p5 : Rule (edge g366) :=
  labelled_rule g366 g372 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6]).get
    8 0 (by exact @boundg372) (by exact @boundg10) (by decide) (by decide)

theorem boundg366 : Universal (edge g366) 10 :=
  ScoreSeed.by_scores ([g366p0, g366p1, g366p3, g366p5] : List (Rule (edge g366))).get 10 4 5 (by decide) middle91

def g364p4 : Rule (edge g364) :=
  labelled_rule g364 g366 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg366) (by exact @boundg10) (by decide) (by decide)

theorem boundg364 : Universal (edge g364) 12 :=
  by_window ([g364p1, g364p4] : List (Rule (edge g364))).get 12 6 0 (by decide) (by decide)

def g362p3 : Rule (edge g362) :=
  labelled_rule g362 g364 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg364) (by exact @boundg10) (by decide) (by decide)

theorem boundg362 : Universal (edge g362) 14 :=
  by_window ([g362p1, g362p3] : List (Rule (edge g362))).get 14 7 0 (by decide) (by decide)

def g352p3 : Rule (edge g352) :=
  labelled_rule g352 g362 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg362) (by exact @boundg10) (by decide) (by decide)

def g375 : Edges 10 := [(0,1), (0,6), (1,5), (1,9), (2,1), (2,3), (2,4), (6,7), (8,0)]

def g376 : Edges 7 := [(0,4), (1,2), (1,3), (4,5), (6,0)]

theorem boundg376 : Universal (edge g376) 7 :=
  combine_pieces g376 g42 g11 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3]).get
    4 4 (by exact @boundg42) (by exact @boundg11) (by decide) (by decide)

def g375p1 : Rule (edge g375) :=
  labelled_rule g375 g376 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inr (.inl 1)]).get
    7 2 (by exact @boundg376) (by exact @boundg8) (by decide) (by decide)

def g377 : Edges 9 := [(0,1), (0,5), (1,4), (1,8), (2,1), (2,3), (5,6), (7,0)]

def g378 : Edges 6 := [(0,3), (1,2), (3,4), (5,0)]

theorem boundg378 : Universal (edge g378) 6 :=
  combine_pieces g378 g11 g9 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg11) (by exact @boundg9) (by decide) (by decide)

def g377p1 : Rule (edge g377) :=
  labelled_rule g377 g378 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inr (.inl 1)]).get
    6 2 (by exact @boundg378) (by exact @boundg8) (by decide) (by decide)

def g379 : Edges 8 := [(0,1), (0,4), (1,3), (1,7), (2,1), (4,5), (6,0)]

def g379p1 : Rule (edge g379) :=
  labelled_rule g379 g107 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inr (.inl 1)]).get
    5 2 (by exact @boundg107) (by exact @boundg8) (by decide) (by decide)

def g379p3 : Rule (edge g379) :=
  labelled_rule g379 g368 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg368) (by exact @boundg10) (by decide) (by decide)

theorem boundg379 : Universal (edge g379) 10 :=
  by_window ([g379p1, g379p3] : List (Rule (edge g379))).get 10 5 0 (by decide) (by decide)

def g377p3 : Rule (edge g377) :=
  labelled_rule g377 g379 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg379) (by exact @boundg10) (by decide) (by decide)

theorem boundg377 : Universal (edge g377) 12 :=
  by_window ([g377p1, g377p3] : List (Rule (edge g377))).get 12 6 0 (by decide) (by decide)

def g375p3 : Rule (edge g375) :=
  labelled_rule g375 g377 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg377) (by exact @boundg10) (by decide) (by decide)

theorem boundg375 : Universal (edge g375) 14 :=
  by_window ([g375p1, g375p3] : List (Rule (edge g375))).get 14 7 0 (by decide) (by decide)

def g352p5 : Rule (edge g352) :=
  labelled_rule g352 g10 g375 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg10) (by exact @boundg375) (by decide) (by decide)

def g352p7 : Rule (edge g352) :=
  labelled_rule g352 g334 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inl 7, .inl 8]).get
    12 1 (by exact @boundg334) (by exact @boundg2) (by decide) (by decide)

theorem boundg352 : Universal (edge g352) 15 :=
  ScoreSeed.by_scores ([g352p0, g352p1, g352p3, g352p5, g352p7] : List (Rule (edge g352))).get 15 7 8 (by decide) (PortOrder.turn_middle (D:=edge g352) (E:=edge g353) (by decide) middle89 (by decide))

def g343p3 : Rule (edge g343) :=
  labelled_rule g343 g352 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg352) (by exact @boundg10) (by decide) (by decide)

def g380 : Edges 11 := [(0,1), (0,7), (1,6), (1,10), (2,1), (2,3), (2,4), (2,5), (7,8), (9,0)]

def g381 : Edges 8 := [(0,5), (1,2), (1,3), (1,4), (5,6), (7,0)]

theorem boundg381 : Universal (edge g381) 8 :=
  combine_pieces g381 g49 g11 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3]).get
    6 4 (by exact @boundg49) (by exact @boundg11) (by decide) (by decide)

def g380p1 : Rule (edge g380) :=
  labelled_rule g380 g381 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inr (.inl 1)]).get
    8 2 (by exact @boundg381) (by exact @boundg8) (by decide) (by decide)

def g380p3 : Rule (edge g380) :=
  labelled_rule g380 g375 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg375) (by exact @boundg10) (by decide) (by decide)

theorem boundg380 : Universal (edge g380) 16 :=
  by_window ([g380p1, g380p3] : List (Rule (edge g380))).get 16 8 0 (by decide) (by decide)

def g343p6 : Rule (edge g343) :=
  labelled_rule g343 g10 g380 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg10) (by exact @boundg380) (by decide) (by decide)

theorem boundg343 : Universal (edge g343) 17 :=
  ScoreSeed.by_scores ([g343p1, g343p2, g343p3, g343p6] : List (Rule (edge g343))).get 17 8 9 (by decide) middle87

theorem boundg342 : Universal (edge g342) 17 :=
  combine_pieces g342 g343 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @boundg343) (by exact @boundg7) (by decide) (by decide)

def g331p9 : Rule (edge g331) :=
  labelled_rule g331 g2 g342 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 17 (by exact @boundg2) (by exact @boundg342) (by decide) (by decide)

def g382 : Edges 16 := [(0,1), (0,7), (1,6), (1,15), (2,1), (2,3), (2,4), (5,2), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0)]

def g383 : Edges 16 := [(0,14), (1,0), (1,2), (2,5), (3,2), (4,2), (6,1), (7,0), (7,8), (8,12), (9,8), (10,8), (11,8), (13,7), (15,1)]

noncomputable def middle95grade : Fin 16 → ℕ := ([0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle95 : PortOrder.Middle (edge g383) 25 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g383) middle95grade 25 10 13 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (0,1,true,0), (6,1,false,0), (15,1,false,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,0,true,0), (13,7,false,0), (12,8,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g383) (edge g2) middle95grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g384 : Edges 13 := [(0,5), (1,2), (1,3), (4,1), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

theorem boundg384 : Universal (edge g384) 14 :=
  combine_pieces g384 g43 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 5 (by exact @boundg43) (by exact @boundg18) (by decide) (by decide)

def g382p1 : Rule (edge g382) :=
  labelled_rule g382 g384 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 1)]).get
    14 2 (by exact @boundg384) (by exact @boundg8) (by decide) (by decide)

def g385 : Edges 14 := [(0,1), (0,7), (1,6), (1,13), (2,1), (2,3), (2,4), (5,2), (7,11), (12,0)]

theorem boundg385 : Universal (edge g385) 15 :=
  combine_pieces g385 g352 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10]).get
    15 3 (by exact @boundg352) (by exact @boundg7) (by decide) (by decide)

def g382p8 : Rule (edge g382) :=
  labelled_rule g382 g2 g385 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 15 (by exact @boundg2) (by exact @boundg385) (by decide) (by decide)

def g386 : Edges 15 := [(0,1), (0,6), (1,5), (1,14), (2,1), (2,3), (4,2), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

def g387 : Edges 15 := [(0,13), (1,0), (1,2), (2,4), (3,2), (5,1), (6,0), (6,7), (7,11), (8,7), (9,7), (10,7), (12,6), (14,1)]

noncomputable def middle96grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle96 : PortOrder.Middle (edge g387) 23 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g387) middle96grade 23 9 11 {7}
    [(6,7,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (0,6,true,0), (12,6,false,0), (13,0,true,0), (1,0,false,0), (2,1,true,0), (4,2,true,0), (5,1,false,0), (3,2,false,0), (14,1,false,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g387) (edge g2) middle96grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g388 : Edges 12 := [(0,4), (1,2), (3,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg388 : Universal (edge g388) 12 :=
  combine_pieces g388 g43 g30 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg43) (by exact @boundg30) (by decide) (by decide)

def g386p1 : Rule (edge g386) :=
  labelled_rule g386 g388 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 1)]).get
    12 2 (by exact @boundg388) (by exact @boundg8) (by decide) (by decide)

def g389 : Edges 13 := [(0,4), (0,12), (1,0), (1,2), (3,1), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6)]

theorem boundg389 : Universal (edge g389) 14 :=
  combine_pieces g389 g93 g357 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5]).get
    11 7 (by exact @boundg93) (by exact @boundg357) (by decide) (by decide)

def g386p0 : Rule (edge g386) :=
  labelled_rule g386 g2 g389 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12)]).get
    1 14 (by exact @boundg2) (by exact @boundg389) (by decide) (by decide)

def g390 : Edges 14 := [(0,1), (0,5), (1,4), (1,13), (2,1), (3,2), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

noncomputable def middle97grade : Fin 14 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle97 : PortOrder.Middle (edge g390) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g390) middle97grade 21 9 11 {1}
    [(0,1,false,0), (4,1,true,0), (2,1,false,0), (5,0,true,0), (12,0,false,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (3,2,false,0), (11,5,true,0), (13,1,true,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g390) (edge g2) middle97grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g391 : Edges 12 := [(0,1), (0,5), (1,4), (1,11), (2,1), (3,2), (5,9), (10,0)]

theorem boundg391 : Universal (edge g391) 12 :=
  combine_pieces g391 g364 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg364) (by exact @boundg7) (by decide) (by decide)

def g390p6 : Rule (edge g390) :=
  labelled_rule g390 g2 g391 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 12 (by exact @boundg2) (by exact @boundg391) (by decide) (by decide)

def g392 : Edges 11 := [(0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

theorem boundg392 : Universal (edge g392) 12 :=
  combine_pieces g392 g43 g14 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg43) (by exact @boundg14) (by decide) (by decide)

def g390p1 : Rule (edge g390) :=
  labelled_rule g390 g392 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 1)]).get
    12 2 (by exact @boundg392) (by exact @boundg8) (by decide) (by decide)

def g393 : Edges 13 := [(0,1), (0,4), (1,12), (2,1), (3,2), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

noncomputable def middle98grade : Fin 13 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle98 : PortOrder.Middle (edge g393) 19 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g393) middle98grade 19 7 10 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (5,4,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (3,2,false,0), (10,4,true,0), (11,0,false,0), (12,1,true,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g393) (edge g2) middle98grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g394 : Edges 11 := [(0,10), (1,0), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4)]

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
