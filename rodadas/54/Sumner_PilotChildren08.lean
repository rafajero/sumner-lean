import Sumner_PilotChildren07

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def middle68grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle68 : PortOrder.Middle (edge g282) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g282) middle68grade 11 4 5 {0}
    [(1,0,true,0), (4,0,true,0), (2,1,false,0), (7,1,false,0), (5,4,true,0), (3,2,false,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g282) (edge g2) middle68grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g283 : Edges 6 := [(1,0), (2,1), (3,4), (5,0)]

def g284 : Edges 4 := [(1,0), (2,1), (3,0)]

def g284p1 : Rule (edge g284) :=
  labelled_rule g284 g2 g14 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1)]).get
    1 2 (by exact @boundg2) (by exact @boundg14) (by decide) (by decide)

def g284p3 : Rule (edge g284) :=
  labelled_rule g284 g10 g122 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ())]).get
    0 3 (by exact @boundg10) (by exact @boundg122) (by decide) (by decide)

theorem boundg284 : Universal (edge g284) 4 :=
  by_window ([g284p1, g284p3] : List (Rule (edge g284))).get 4 0 2 (by decide) (by decide)

theorem boundg283 : Universal (edge g283) 6 :=
  combine_pieces g283 g284 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3]).get
    4 2 (by exact @boundg284) (by exact @boundg9) (by decide) (by decide)

def g282p0 : Rule (edge g282) :=
  labelled_rule g282 g2 g283 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg283) (by decide) (by decide)

def g282p1 : Rule (edge g282) :=
  labelled_rule g282 g267 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg267) (by exact @boundg10) (by decide) (by decide)

def g282p3 : Rule (edge g282) :=
  labelled_rule g282 g10 g280 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg10) (by exact @boundg280) (by decide) (by decide)

theorem boundg282 : Universal (edge g282) 11 :=
  ScoreSeed.by_scores ([g282p0, g282p1, g282p3] : List (Rule (edge g282))).get 11 4 5 (by decide) middle68

def g265p4 : Rule (edge g265) :=
  labelled_rule g265 g282 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @boundg282) (by exact @boundg10) (by decide) (by decide)

theorem boundg265 : Universal (edge g265) 12 :=
  ScoreSeed.by_scores ([g265p0, g265p1, g265p3, g265p4] : List (Rule (edge g265))).get 12 5 6 (by decide) middle62

def g262p3 : Rule (edge g262) :=
  labelled_rule g262 g265 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg265) (by exact @boundg10) (by decide) (by decide)

def g285 : Edges 9 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,6), (7,0), (8,1)]

noncomputable def middle69grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle69 : PortOrder.Middle (edge g285) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g285) middle69grade 12 5 6 {1}
    [(0,1,false,0), (2,1,false,0), (8,1,false,0), (5,0,true,0), (3,2,true,0), (6,5,true,0), (7,0,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g285) (edge g2) middle69grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g286 : Edges 7 := [(0,3), (1,0), (1,2), (4,5), (6,0)]

theorem boundg286 : Universal (edge g286) 7 :=
  combine_pieces g286 g257 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4]).get
    5 2 (by exact @boundg257) (by exact @boundg9) (by decide) (by decide)

def g285p0 : Rule (edge g285) :=
  labelled_rule g285 g2 g286 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg286) (by decide) (by decide)

def g287 : Edges 7 := [(0,3), (1,2), (3,4), (5,0)]

theorem boundg287 : Universal (edge g287) 7 :=
  combine_pieces g287 g11 g176 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inr 2]).get
    4 3 (by exact @boundg11) (by exact @boundg176) (by decide) (by decide)

def g285p1 : Rule (edge g285) :=
  labelled_rule g285 g287 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg287) (by exact @boundg2) (by decide) (by decide)

def g288 : Edges 8 := [(0,1), (0,4), (1,3), (4,5), (6,0), (7,1)]

theorem boundg288 : Universal (edge g288) 8 :=
  combine_pieces g288 g273 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg273) (by exact @boundg2) (by decide) (by decide)

def g285p2 : Rule (edge g285) :=
  labelled_rule g285 g10 g288 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg288) (by decide) (by decide)

def g285p3 : Rule (edge g285) :=
  labelled_rule g285 g269 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg269) (by exact @boundg10) (by decide) (by decide)

theorem boundg285 : Universal (edge g285) 12 :=
  ScoreSeed.by_scores ([g285p0, g285p1, g285p2, g285p3] : List (Rule (edge g285))).get 12 5 6 (by decide) middle69

def g262p4 : Rule (edge g262) :=
  labelled_rule g262 g10 g285 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg10) (by exact @boundg285) (by decide) (by decide)

theorem boundg262 : Universal (edge g262) 14 :=
  ScoreSeed.by_scores ([g262p0, g262p1, g262p3, g262p4] : List (Rule (edge g262))).get 14 6 7 (by decide) middle61

def g249p3 : Rule (edge g249) :=
  labelled_rule g249 g262 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg262) (by exact @boundg10) (by decide) (by decide)

def g289 : Edges 10 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,7), (8,0), (9,1)]

noncomputable def middle70grade : Fin 10 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle70 : PortOrder.Middle (edge g289) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g289) middle70grade 14 6 7 {1}
    [(0,1,false,0), (2,1,false,0), (9,1,false,0), (6,0,true,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,0,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g289) (edge g2) middle70grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g290 : Edges 8 := [(0,4), (1,0), (1,2), (1,3), (5,6), (7,0)]

theorem boundg290 : Universal (edge g290) 8 :=
  combine_pieces g290 g258 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5]).get
    8 2 (by exact @boundg258) (by exact @boundg9) (by decide) (by decide)

def g289p0 : Rule (edge g289) :=
  labelled_rule g289 g2 g290 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg290) (by decide) (by decide)

def g291 : Edges 8 := [(0,4), (1,2), (1,3), (4,5), (6,0)]

theorem boundg291 : Universal (edge g291) 8 :=
  combine_pieces g291 g42 g261 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 5 (by exact @boundg42) (by exact @boundg261) (by decide) (by decide)

def g289p1 : Rule (edge g289) :=
  labelled_rule g289 g291 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg291) (by exact @boundg2) (by decide) (by decide)

def g292 : Edges 9 := [(0,1), (0,5), (1,4), (5,6), (7,0), (8,1)]

theorem boundg292 : Universal (edge g292) 9 :=
  combine_pieces g292 g273 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg273) (by exact @boundg8) (by decide) (by decide)

def g289p2 : Rule (edge g289) :=
  labelled_rule g289 g10 g292 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg10) (by exact @boundg292) (by decide) (by decide)

def g289p3 : Rule (edge g289) :=
  labelled_rule g289 g285 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg285) (by exact @boundg10) (by decide) (by decide)

theorem boundg289 : Universal (edge g289) 14 :=
  ScoreSeed.by_scores ([g289p0, g289p1, g289p2, g289p3] : List (Rule (edge g289))).get 14 6 7 (by decide) middle70

def g249p5 : Rule (edge g249) :=
  labelled_rule g249 g10 g289 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg10) (by exact @boundg289) (by decide) (by decide)

theorem boundg249 : Universal (edge g249) 15 :=
  ScoreSeed.by_scores ([g249p0, g249p1, g249p3, g249p5] : List (Rule (edge g249))).get 15 6 8 (by decide) middle58

theorem boundg248 : Universal (edge g248) 15 :=
  combine_pieces g248 g249 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10]).get
    15 3 (by exact @boundg249) (by exact @boundg7) (by decide) (by decide)

def g245p8 : Rule (edge g245) :=
  labelled_rule g245 g2 g248 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 15 (by exact @boundg2) (by exact @boundg248) (by decide) (by decide)

def g293 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (14,1)]

noncomputable def middle71grade : Fin 15 → ℕ := ([0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle71 : PortOrder.Middle (edge g293) 23 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g293) middle71grade 23 10 13 {1}
    [(0,1,false,0), (2,1,false,0), (14,1,false,0), (6,0,true,0), (13,0,false,0), (3,2,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (4,2,false,0), (12,6,true,0), (11,7,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g293) (edge g2) middle71grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g294 : Edges 13 := [(0,4), (1,2), (3,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg294 : Universal (edge g294) 13 :=
  combine_pieces g294 g43 g254 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 3]).get
    12 4 (by exact @boundg43) (by exact @boundg254) (by decide) (by decide)

def g293p1 : Rule (edge g293) :=
  labelled_rule g293 g294 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 1 (by exact @boundg294) (by exact @boundg2) (by decide) (by decide)

def g295 : Edges 13 := [(0,4), (1,0), (1,2), (3,1), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

theorem boundg295 : Universal (edge g295) 14 :=
  combine_pieces g295 g93 g253 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5]).get
    11 7 (by exact @boundg93) (by exact @boundg253) (by decide) (by decide)

def g293p0 : Rule (edge g293) :=
  labelled_rule g293 g2 g295 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12)]).get
    1 14 (by exact @boundg2) (by exact @boundg295) (by decide) (by decide)

def g296 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,1)]

noncomputable def middle72grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle72 : PortOrder.Middle (edge g296) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g296) middle72grade 21 9 11 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (0,5,false,0), (11,5,true,0), (1,0,true,0), (2,1,false,0), (13,1,false,0), (3,2,false,0), (12,0,false,0), (4,1,true,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g296) (edge g2) middle72grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g297 : Edges 12 := [(0,3), (1,0), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg297 : Universal (edge g297) 12 :=
  combine_pieces g297 g93 g256 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    11 5 (by exact @boundg93) (by exact @boundg256) (by decide) (by decide)

def g296p0 : Rule (edge g296) :=
  labelled_rule g296 g2 g297 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg2) (by exact @boundg297) (by decide) (by decide)

def g298 : Edges 12 := [(0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

theorem boundg298 : Universal (edge g298) 12 :=
  combine_pieces g298 g43 g268 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 2]).get
    12 3 (by exact @boundg43) (by exact @boundg268) (by decide) (by decide)

def g296p1 : Rule (edge g296) :=
  labelled_rule g296 g298 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 1 (by exact @boundg298) (by exact @boundg2) (by decide) (by decide)

def g299 : Edges 13 := [(0,1), (0,4), (1,3), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,1)]

noncomputable def middle73grade : Fin 13 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle73 : PortOrder.Middle (edge g299) 19 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g299) middle73grade 19 7 10 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (5,4,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (12,1,false,0), (10,4,true,0), (11,0,false,0), (3,1,true,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g299) (edge g2) middle73grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g300 : Edges 11 := [(0,1), (0,4), (1,3), (2,1), (4,8), (9,0), (10,1)]

theorem boundg300 : Universal (edge g300) 11 :=
  combine_pieces g300 g269 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg269) (by exact @boundg7) (by decide) (by decide)

def g299p5 : Rule (edge g299) :=
  labelled_rule g299 g2 g300 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg300) (by decide) (by decide)

def g301 : Edges 11 := [(0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0)]

theorem boundg301 : Universal (edge g301) 12 :=
  combine_pieces g301 g43 g8 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1]).get
    12 2 (by exact @boundg43) (by exact @boundg8) (by decide) (by decide)

def g299p1 : Rule (edge g299) :=
  labelled_rule g299 g301 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg301) (by exact @boundg2) (by decide) (by decide)

def g302 : Edges 12 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0), (11,1)]

noncomputable def middle74grade : Fin 12 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle74 : PortOrder.Middle (edge g302) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g302) middle74grade 17 7 9 {1}
    [(0,1,false,0), (11,1,false,0), (3,0,true,0), (4,3,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (10,0,false,0), (9,3,true,0), (2,1,true,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g302) (edge g2) middle74grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g303 : Edges 10 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,3), (8,0), (9,1)]

def g304 : Edges 5 := [(0,1), (1,2), (3,0), (4,1)]

theorem boundg304 : Universal (edge g304) 5 :=
  PortSmall.certified g304 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 3, 0, 4]).get, ([1, 3, 4, 0, 2]).get, ([0, 1, 2, 4, 3]).get, ([1, 2, 4, 3, 0]).get, ([0, 1, 4, 2, 3]).get, ([0, 4, 1, 2, 3]).get] (by decide) (by decide) (by decide)

theorem boundg303 : Universal (edge g303) 10 :=
  combine_pieces g303 g4 g304 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 5 (by exact @boundg4) (by exact @boundg304) (by decide) (by decide)

def g302p3 : Rule (edge g302) :=
  labelled_rule g302 g303 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    10 1 (by exact @boundg303) (by exact @boundg2) (by decide) (by decide)

def g305 : Edges 10 := [(0,1), (0,3), (1,2), (3,7), (8,0), (9,1)]

theorem boundg305 : Universal (edge g305) 10 :=
  combine_pieces g305 g273 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg273) (by exact @boundg7) (by decide) (by decide)

def g302p4 : Rule (edge g302) :=
  labelled_rule g302 g2 g305 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg305) (by decide) (by decide)

def g306 : Edges 11 := [(0,1), (0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0), (10,1)]

noncomputable def middle75grade : Fin 11 → ℕ := ([0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle75 : PortOrder.Middle (edge g306) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g306) middle75grade 16 7 8 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (0,2,false,0), (1,0,true,0), (10,1,false,0), (8,2,true,0), (9,0,false,0), (7,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g306) (edge g2) middle75grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g307 : Edges 9 := [(0,1), (2,3), (2,4), (2,5), (6,2), (7,0), (8,1)]

theorem boundg307 : Universal (edge g307) 9 :=
  combine_pieces g307 g4 g276 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3]).get
    7 4 (by exact @boundg4) (by exact @boundg276) (by decide) (by decide)

def g306p2 : Rule (edge g306) :=
  labelled_rule g306 g307 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    9 1 (by exact @boundg307) (by exact @boundg2) (by decide) (by decide)

def g308 : Edges 9 := [(0,1), (0,2), (2,6), (7,0), (8,1)]

theorem boundg308 : Universal (edge g308) 9 :=
  combine_pieces g308 g275 g7 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5]).get
    7 3 (by exact @boundg275) (by exact @boundg7) (by decide) (by decide)

def g306p3 : Rule (edge g306) :=
  labelled_rule g306 g2 g308 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg2) (by exact @boundg308) (by decide) (by decide)

def g309 : Edges 10 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,0)]

theorem boundg309 : Universal (edge g309) 12 :=
  combine_pieces g309 g43 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    12 1 (by exact @boundg43) (by exact @boundg2) (by decide) (by decide)

def g306p1 : Rule (edge g306) :=
  labelled_rule g306 g309 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg309) (by exact @boundg10) (by decide) (by decide)

def g310 : Edges 10 := [(0,1), (0,2), (2,7), (3,2), (3,4), (3,5), (3,6), (8,0), (9,1)]

noncomputable def middle76grade : Fin 10 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle76 : PortOrder.Middle (edge g310) 15 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g310) middle76grade 15 7 8 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (0,2,false,0), (1,0,true,0), (9,1,false,0), (6,3,true,0), (8,0,false,0), (7,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g310) (edge g2) middle76grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g311 : Edges 8 := [(0,1), (2,3), (2,4), (2,5), (6,0), (7,1)]

theorem boundg311 : Universal (edge g311) 8 :=
  combine_pieces g311 g49 g276 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3]).get
    6 4 (by exact @boundg49) (by exact @boundg276) (by decide) (by decide)

def g310p2 : Rule (edge g310) :=
  labelled_rule g310 g311 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7]).get
    8 1 (by exact @boundg311) (by exact @boundg2) (by decide) (by decide)

def g310p3 : Rule (edge g310) :=
  labelled_rule g310 g10 g308 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg10) (by exact @boundg308) (by decide) (by decide)

def g312 : Edges 9 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5), (7,0)]

theorem boundg312 : Universal (edge g312) 11 :=
  combine_pieces g312 g46 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    11 1 (by exact @boundg46) (by exact @boundg2) (by decide) (by decide)

def g310p1 : Rule (edge g310) :=
  labelled_rule g310 g312 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 0 (by exact @boundg312) (by exact @boundg10) (by decide) (by decide)

theorem boundg310 : Universal (edge g310) 15 :=
  ScoreSeed.by_scores ([g310p2, g310p3, g310p1] : List (Rule (edge g310))).get 15 7 8 (by decide) middle76

def g306p7 : Rule (edge g306) :=
  labelled_rule g306 g10 g310 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @boundg10) (by exact @boundg310) (by decide) (by decide)

theorem boundg306 : Universal (edge g306) 16 :=
  ScoreSeed.by_scores ([g306p2, g306p3, g306p1, g306p7] : List (Rule (edge g306))).get 16 7 8 (by decide) middle75

def g302p2 : Rule (edge g302) :=
  labelled_rule g302 g306 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg306) (by exact @boundg10) (by decide) (by decide)

def g313 : Edges 11 := [(0,1), (0,3), (1,2), (3,8), (4,3), (4,5), (4,6), (4,7), (9,0), (10,1)]

noncomputable def middle77grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle77 : PortOrder.Middle (edge g313) 16 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g313) middle77grade 16 7 9 {1}
    [(0,1,false,0), (10,1,false,0), (3,0,true,0), (4,3,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (9,0,false,0), (8,3,true,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g313) (edge g2) middle77grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g314 : Edges 9 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,0), (8,1)]

theorem boundg314 : Universal (edge g314) 9 :=
  combine_pieces g314 g49 g304 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4]).get
    6 5 (by exact @boundg49) (by exact @boundg304) (by decide) (by decide)

def g313p3 : Rule (edge g313) :=
  labelled_rule g313 g314 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    9 1 (by exact @boundg314) (by exact @boundg2) (by decide) (by decide)

def g313p4 : Rule (edge g313) :=
  labelled_rule g313 g10 g305 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg10) (by exact @boundg305) (by decide) (by decide)

def g313p2 : Rule (edge g313) :=
  labelled_rule g313 g310 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 0 (by exact @boundg310) (by exact @boundg10) (by decide) (by decide)

theorem boundg313 : Universal (edge g313) 16 :=
  ScoreSeed.by_scores ([g313p3, g313p4, g313p2] : List (Rule (edge g313))).get 16 7 9 (by decide) middle77

def g302p8 : Rule (edge g302) :=
  labelled_rule g302 g10 g313 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg10) (by exact @boundg313) (by decide) (by decide)

theorem boundg302 : Universal (edge g302) 17 :=
  ScoreSeed.by_scores ([g302p3, g302p4, g302p2, g302p8] : List (Rule (edge g302))).get 17 7 9 (by decide) middle74

def g299p2 : Rule (edge g299) :=
  labelled_rule g299 g10 g302 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg10) (by exact @boundg302) (by decide) (by decide)

def g315 : Edges 12 := [(0,1), (0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0), (11,1)]

noncomputable def middle78grade : Fin 12 → ℕ := ([0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle78 : PortOrder.Middle (edge g315) 18 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g315) middle78grade 18 6 9 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (0,3,false,0), (9,3,true,0), (1,0,true,0), (2,1,false,0), (11,1,false,0), (7,4,true,0), (10,0,false,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g315) (edge g2) middle78grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g316 : Edges 10 := [(0,1), (0,3), (2,1), (3,7), (8,0), (9,1)]

theorem boundg316 : Universal (edge g316) 10 :=
  combine_pieces g316 g280 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg280) (by exact @boundg7) (by decide) (by decide)

def g315p4 : Rule (edge g315) :=
  labelled_rule g315 g2 g316 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg316) (by decide) (by decide)

def g315p1 : Rule (edge g315) :=
  labelled_rule g315 g301 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg301) (by exact @boundg10) (by decide) (by decide)

def g315p2 : Rule (edge g315) :=
  labelled_rule g315 g10 g306 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg10) (by exact @boundg306) (by decide) (by decide)

theorem boundg315 : Universal (edge g315) 18 :=
  ScoreSeed.by_scores ([g315p4, g315p1, g315p2] : List (Rule (edge g315))).get 18 6 9 (by decide) middle78

def g299p3 : Rule (edge g299) :=
  labelled_rule g299 g315 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg315) (by exact @boundg10) (by decide) (by decide)

theorem boundg299 : Universal (edge g299) 19 :=
  ScoreSeed.by_scores ([g299p5, g299p1, g299p2, g299p3] : List (Rule (edge g299))).get 19 7 10 (by decide) middle73

def g296p3 : Rule (edge g296) :=
  labelled_rule g296 g10 g299 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg10) (by exact @boundg299) (by decide) (by decide)

def g317 : Edges 13 := [(0,1), (0,4), (2,1), (3,2), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,1)]

noncomputable def middle79grade : Fin 13 → ℕ := ([0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle79 : PortOrder.Middle (edge g317) 19 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g317) middle79grade 19 7 10 {4}
    [(0,4,false,0), (5,4,false,0), (1,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (2,1,false,0), (12,1,false,0), (3,2,false,0), (11,0,false,0), (10,4,true,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g317) (edge g2) middle79grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g318 : Edges 11 := [(1,0), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

theorem boundg318 : Universal (edge g318) 11 :=
  combine_pieces g318 g93 g284 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 3]).get
    11 4 (by exact @boundg93) (by exact @boundg284) (by decide) (by decide)

def g317p0 : Rule (edge g317) :=
  labelled_rule g317 g2 g318 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg318) (by decide) (by decide)

def g317p1 : Rule (edge g317) :=
  labelled_rule g317 g298 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg298) (by exact @boundg10) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
