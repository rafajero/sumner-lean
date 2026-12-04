import Sumner_PortCases05

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g321p7 : Rule (edge g321) :=
  labelled_rule g321 g1 g323 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ())]).get
    0 10 (by exact @boundg1) (by exact @boundg323) (by decide) (by decide)

theorem boundg321 : Universal (edge g321) 11 :=
  ScoreSeed.by_scores ([g321p1, g321p2, g321p7] : List (Rule (edge g321))).get 11 4 5 (by decide) middle55

def g318p7 : Rule (edge g318) :=
  labelled_rule g318 g1 g321 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 11 (by exact @boundg1) (by exact @boundg321) (by decide) (by decide)

theorem boundg318 : Universal (edge g318) 13 :=
  ScoreSeed.by_scores ([g318p2, g318p1, g318p7] : List (Rule (edge g318))).get 13 4 6 (by decide) middle54

theorem boundg317 : Universal (edge g317) 15 :=
  combine_pieces g317 g318 g120 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @boundg318) (by exact @boundg120) (by decide) (by decide)

def g301p1 : Rule (edge g301) :=
  labelled_rule g301 g317 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg317) (by exact @boundg37) (by decide) (by decide)

def g325 : Edges 14 := [(0,1), (0,6), (1,5), (2,1), (3,2), (4,2), (7,6), (7,8), (7,9), (7,10), (11,7), (12,0), (13,0)]

noncomputable def middle56grade : Fin 14 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle56 : PortOrder.Middle (edge g325) 21 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g325) middle56grade 21 8 11 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (12,0,false,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (3,2,false,0), (4,2,false,0), (13,0,false,0), (5,1,true,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g325) (edge g37) middle56grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g326 : Edges 12 := [(0,1), (0,6), (1,5), (2,1), (3,2), (4,2), (10,0), (11,0)]

theorem boundg326 : Universal (edge g326) 12 :=
  combine_pieces g326 g305 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8]).get
    12 3 (by exact @boundg305) (by exact @boundg25) (by decide) (by decide)

def g325p7 : Rule (edge g325) :=
  labelled_rule g325 g37 g326 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11)]).get
    1 12 (by exact @boundg37) (by exact @boundg326) (by decide) (by decide)

def g327 : Edges 12 := [(0,4), (2,1), (3,1), (5,4), (5,6), (5,7), (5,8), (9,5), (10,0), (11,0)]

theorem boundg327 : Universal (edge g327) 13 :=
  combine_pieces g327 g318 g14 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 4 (by exact @boundg318) (by exact @boundg14) (by decide) (by decide)

def g325p1 : Rule (edge g325) :=
  labelled_rule g325 g327 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg327) (by exact @boundg37) (by decide) (by decide)

def g328 : Edges 13 := [(0,1), (0,5), (1,4), (2,1), (3,2), (6,5), (6,7), (6,8), (6,9), (10,6), (11,0), (12,0)]

noncomputable def middle57grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0]).get

theorem middle57 : PortOrder.Middle (edge g328) 19 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g328) middle57grade 19 6 9 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (0,5,false,0), (1,0,true,0), (4,1,true,0), (11,0,false,0), (2,1,false,0), (3,2,false,0), (12,0,false,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g328) (edge g37) middle57grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g329 : Edges 10 := [(0,3), (1,0), (2,1), (5,4), (5,6), (5,7), (5,8), (9,5)]

theorem boundg329 : Universal (edge g329) 10 :=
  combine_pieces g329 g290 g62 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 4 (by exact @boundg290) (by exact @boundg62) (by decide) (by decide)

def g328p0 : Rule (edge g328) :=
  labelled_rule g328 g9 g329 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 10 (by exact @boundg9) (by exact @boundg329) (by decide) (by decide)

def g330 : Edges 12 := [(0,1), (1,4), (2,1), (3,2), (5,6), (5,7), (5,8), (9,5), (10,0), (11,0)]

def g331 : Edges 7 := [(0,1), (1,4), (2,1), (3,2), (5,0), (6,0)]

def g331p0 : Rule (edge g331) :=
  labelled_rule g331 g9 g62 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg62) (by decide) (by decide)

def g332 : Edges 5 := [(0,1), (1,2), (3,0), (4,0)]

def g332p0 : Rule (edge g332) :=
  labelled_rule g332 g9 g44 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1]).get
    2 2 (by exact @boundg9) (by exact @boundg44) (by decide) (by decide)

def g332p3 : Rule (edge g332) :=
  labelled_rule g332 g1 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3)]).get
    0 4 (by exact @boundg1) (by exact @boundg40) (by decide) (by decide)

theorem boundg332 : Universal (edge g332) 6 :=
  by_window ([g332p0, g332p3] : List (Rule (edge g332))).get 6 0 2 (by decide) (by decide)

def g331p2 : Rule (edge g331) :=
  labelled_rule g331 g37 g332 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    1 6 (by exact @boundg37) (by exact @boundg332) (by decide) (by decide)

def g333 : Edges 6 := [(0,1), (1,3), (2,1), (4,0), (5,0)]

def g333p0 : Rule (edge g333) :=
  labelled_rule g333 g9 g68 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg9) (by exact @boundg68) (by decide) (by decide)

def g333p4 : Rule (edge g333) :=
  labelled_rule g333 g1 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg64) (by decide) (by decide)

theorem boundg333 : Universal (edge g333) 7 :=
  by_window ([g333p0, g333p4] : List (Rule (edge g333))).get 7 0 3 (by decide) (by decide)

def g331p3 : Rule (edge g331) :=
  labelled_rule g331 g1 g333 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg1) (by exact @boundg333) (by decide) (by decide)

theorem boundg331 : Universal (edge g331) 8 :=
  by_window ([g331p0, g331p2, g331p3] : List (Rule (edge g331))).get 8 0 4 (by decide) (by decide)

theorem boundg330 : Universal (edge g330) 13 :=
  combine_pieces g330 g39 g331 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6]).get
    7 8 (by exact @boundg39) (by exact @boundg331) (by decide) (by decide)

def g328p5 : Rule (edge g328) :=
  labelled_rule g328 g330 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg330) (by exact @boundg1) (by decide) (by decide)

def g334 : Edges 12 := [(0,1), (0,4), (1,3), (2,1), (5,4), (5,6), (5,7), (5,8), (9,5), (10,0), (11,0)]

noncomputable def middle58grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle58 : PortOrder.Middle (edge g334) 17 5 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g334) middle58grade 17 5 8 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (0,4,false,0), (1,0,true,0), (3,1,true,0), (8,5,true,0), (10,0,false,0), (2,1,false,0), (11,0,false,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g334) (edge g37) middle58grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g335 : Edges 9 := [(0,2), (1,0), (4,3), (4,5), (4,6), (4,7), (8,4)]

theorem boundg335 : Universal (edge g335) 9 :=
  combine_pieces g335 g290 g68 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 3 (by exact @boundg290) (by exact @boundg68) (by decide) (by decide)

def g334p0 : Rule (edge g334) :=
  labelled_rule g334 g9 g335 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 9 (by exact @boundg9) (by exact @boundg335) (by decide) (by decide)

def g336 : Edges 11 := [(0,1), (1,3), (2,1), (4,5), (4,6), (4,7), (8,4), (9,0), (10,0)]

theorem boundg336 : Universal (edge g336) 12 :=
  combine_pieces g336 g39 g333 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 7 (by exact @boundg39) (by exact @boundg333) (by decide) (by decide)

def g334p4 : Rule (edge g334) :=
  labelled_rule g334 g336 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg336) (by exact @boundg1) (by decide) (by decide)

def g337 : Edges 11 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,6), (4,7), (8,4), (9,0), (10,0)]

noncomputable def middle59grade : Fin 11 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle59 : PortOrder.Middle (edge g337) 16 5 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g337) middle59grade 16 5 8 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,true,0), (7,4,true,0), (9,0,false,0), (10,0,false,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g337) (edge g37) middle59grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g338 : Edges 9 := [(0,1), (0,3), (1,2), (7,0), (8,0)]

theorem boundg338 : Universal (edge g338) 9 :=
  combine_pieces g338 g294 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5]).get
    7 3 (by exact @boundg294) (by exact @boundg25) (by decide) (by decide)

def g337p4 : Rule (edge g337) :=
  labelled_rule g337 g37 g338 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg37) (by exact @boundg338) (by decide) (by decide)

def g339 : Edges 10 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,3), (8,0), (9,0)]

theorem boundg339 : Universal (edge g339) 11 :=
  combine_pieces g339 g39 g332 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 6 (by exact @boundg39) (by exact @boundg332) (by decide) (by decide)

def g337p3 : Rule (edge g337) :=
  labelled_rule g337 g339 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg339) (by exact @boundg1) (by decide) (by decide)

def g340 : Edges 10 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,6), (4,7), (8,0), (9,0)]

noncomputable def middle60grade : Fin 10 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0, 0]).get

theorem middle60 : PortOrder.Middle (edge g340) 15 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g340) middle60grade 15 5 7 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,true,0), (7,4,true,0), (8,0,false,0), (9,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g340) (edge g37) middle60grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g340p4 : Rule (edge g340) :=
  labelled_rule g340 g1 g338 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg1) (by exact @boundg338) (by decide) (by decide)

def g341 : Edges 9 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,0), (8,0)]

theorem boundg341 : Universal (edge g341) 10 :=
  combine_pieces g341 g77 g332 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4]).get
    6 6 (by exact @boundg77) (by exact @boundg332) (by decide) (by decide)

def g340p3 : Rule (edge g340) :=
  labelled_rule g340 g341 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg341) (by exact @boundg1) (by decide) (by decide)

def g342 : Edges 7 := [(0,1), (3,2), (3,4), (3,5), (3,6)]

def g343 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

def g343p1 : Rule (edge g343) :=
  labelled_rule g343 g1 g2 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

theorem boundg343 : Universal (edge g343) 8 :=
  by_window ([g343p1] : List (Rule (edge g343))).get 8 0 4 (by decide) (by decide)

theorem boundg342 : Universal (edge g342) 8 :=
  combine_pieces g342 g343 g44 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 2 (by exact @boundg343) (by exact @boundg44) (by decide) (by decide)

def g340p0 : Rule (edge g340) :=
  labelled_rule g340 g9 g342 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 8 (by exact @boundg9) (by exact @boundg342) (by decide) (by decide)

theorem boundg340 : Universal (edge g340) 15 :=
  ScoreSeed.by_scores ([g340p4, g340p3, g340p0] : List (Rule (edge g340))).get 15 5 7 (by decide) middle60

def g337p8 : Rule (edge g337) :=
  labelled_rule g337 g1 g340 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @boundg1) (by exact @boundg340) (by decide) (by decide)

theorem boundg337 : Universal (edge g337) 16 :=
  ScoreSeed.by_scores ([g337p4, g337p3, g337p8] : List (Rule (edge g337))).get 16 5 8 (by decide) middle59

def g334p2 : Rule (edge g334) :=
  labelled_rule g334 g1 g337 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg1) (by exact @boundg337) (by decide) (by decide)

def g344 : Edges 10 := [(0,1), (0,4), (1,3), (2,1), (8,0), (9,0)]

def g345 : Edges 7 := [(0,1), (0,4), (1,3), (2,1), (5,0), (6,0)]

def g345p0 : Rule (edge g345) :=
  labelled_rule g345 g9 g312 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg312) (by decide) (by decide)

def g345p2 : Rule (edge g345) :=
  labelled_rule g345 g1 g294 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg1) (by exact @boundg294) (by decide) (by decide)

theorem boundg345 : Universal (edge g345) 9 :=
  by_window ([g345p0, g345p2] : List (Rule (edge g345))).get 9 0 4 (by decide) (by decide)

theorem boundg344 : Universal (edge g344) 10 :=
  combine_pieces g344 g345 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6]).get
    9 3 (by exact @boundg345) (by exact @boundg25) (by decide) (by decide)

def g334p5 : Rule (edge g334) :=
  labelled_rule g334 g37 g344 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg37) (by exact @boundg344) (by decide) (by decide)

theorem boundg334 : Universal (edge g334) 17 :=
  ScoreSeed.by_scores ([g334p0, g334p4, g334p2, g334p5] : List (Rule (edge g334))).get 17 5 8 (by decide) middle58

def g328p3 : Rule (edge g328) :=
  labelled_rule g328 g1 g334 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg1) (by exact @boundg334) (by decide) (by decide)

theorem boundg328 : Universal (edge g328) 19 :=
  ScoreSeed.by_scores ([g328p0, g328p5, g328p3] : List (Rule (edge g328))).get 19 6 9 (by decide) middle57

def g325p3 : Rule (edge g325) :=
  labelled_rule g325 g1 g328 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg1) (by exact @boundg328) (by decide) (by decide)

def g346 : Edges 13 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9), (10,6), (11,0), (12,0)]

def g347 : Edges 13 := [(0,11), (0,12), (1,0), (1,2), (2,3), (2,4), (5,0), (5,6), (6,10), (7,6), (8,6), (9,6)]

noncomputable def middle61grade : Fin 13 → ℕ := ([9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle61 : PortOrder.Middle (edge g347) 19 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g347) middle61grade 19 8 12 {0}
    [(1,0,false,0), (5,0,false,0), (6,5,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (2,1,true,0), (3,2,true,0), (4,2,true,0), (11,0,true,0), (12,0,true,0), (10,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g347) (edge g37) middle61grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 12 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g348 : Edges 11 := [(0,1), (0,5), (2,1), (3,2), (4,2), (9,0), (10,0)]

def g349 : Edges 8 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,0), (7,0)]

def g350 : Edges 5 := [(1,0), (2,1), (3,1)]

theorem boundg350 : Universal (edge g350) 5 :=
  combine_pieces g350 g252 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    5 1 (by exact @boundg252) (by exact @boundg37) (by decide) (by decide)

def g349p0 : Rule (edge g349) :=
  labelled_rule g349 g9 g350 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg9) (by exact @boundg350) (by decide) (by decide)

def g351 : Edges 7 := [(0,1), (0,4), (2,1), (3,2), (5,0), (6,0)]

def g351p0 : Rule (edge g351) :=
  labelled_rule g351 g9 g316 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg316) (by decide) (by decide)

def g352 : Edges 6 := [(0,1), (0,3), (2,1), (4,0), (5,0)]

def g353 : Edges 3 := [(1,0)]

theorem boundg353 : Universal (edge g353) 3 :=
  combine_pieces g353 g7 g37 ([.inl 0, .inl 1, .inr 0]).get
    2 1 (by exact @boundg7) (by exact @boundg37) (by decide) (by decide)

def g352p0 : Rule (edge g352) :=
  labelled_rule g352 g9 g353 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg9) (by exact @boundg353) (by decide) (by decide)

def g352p4 : Rule (edge g352) :=
  labelled_rule g352 g1 g314 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg314) (by decide) (by decide)

theorem boundg352 : Universal (edge g352) 7 :=
  by_window ([g352p0, g352p4] : List (Rule (edge g352))).get 7 0 3 (by decide) (by decide)

def g351p3 : Rule (edge g351) :=
  labelled_rule g351 g1 g352 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg1) (by exact @boundg352) (by decide) (by decide)

theorem boundg351 : Universal (edge g351) 9 :=
  by_window ([g351p0, g351p3] : List (Rule (edge g351))).get 9 0 4 (by decide) (by decide)

def g349p3 : Rule (edge g349) :=
  labelled_rule g349 g1 g351 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg1) (by exact @boundg351) (by decide) (by decide)

theorem boundg349 : Universal (edge g349) 11 :=
  by_window ([g349p0, g349p3] : List (Rule (edge g349))).get 11 0 5 (by decide) (by decide)

theorem boundg348 : Universal (edge g348) 11 :=
  combine_pieces g348 g349 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7]).get
    11 3 (by exact @boundg349) (by exact @boundg25) (by decide) (by decide)

def g346p6 : Rule (edge g346) :=
  labelled_rule g346 g37 g348 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inr (.inl 9), .inr (.inl 10)]).get
    1 11 (by exact @boundg37) (by exact @boundg348) (by decide) (by decide)

def g346p1 : Rule (edge g346) :=
  labelled_rule g346 g327 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg327) (by exact @boundg1) (by decide) (by decide)

def g354 : Edges 12 := [(0,1), (0,4), (2,1), (3,2), (5,4), (5,6), (5,7), (5,8), (9,5), (10,0), (11,0)]

noncomputable def middle62grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle62 : PortOrder.Middle (edge g354) 17 5 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g354) middle62grade 17 5 8 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (0,4,false,0), (1,0,true,0), (8,5,true,0), (10,0,false,0), (2,1,false,0), (3,2,false,0), (11,0,false,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g354) (edge g37) middle62grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g355 : Edges 9 := [(1,0), (2,1), (4,3), (4,5), (4,6), (4,7), (8,4)]

theorem boundg355 : Universal (edge g355) 9 :=
  combine_pieces g355 g290 g193 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 3 (by exact @boundg290) (by exact @boundg193) (by decide) (by decide)

def g354p0 : Rule (edge g354) :=
  labelled_rule g354 g9 g355 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 9 (by exact @boundg9) (by exact @boundg355) (by decide) (by decide)

def g356 : Edges 11 := [(0,1), (2,1), (3,2), (4,5), (4,6), (4,7), (8,4), (9,0), (10,0)]

def g357 : Edges 6 := [(0,1), (2,1), (3,2), (4,0), (5,0)]

def g357p0 : Rule (edge g357) :=
  labelled_rule g357 g9 g193 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg9) (by exact @boundg193) (by decide) (by decide)

def g358 : Edges 5 := [(0,1), (2,1), (3,0), (4,0)]

theorem boundg358 : Universal (edge g358) 5 :=
  PortSmall.certified g358 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 0, 3]).get, ([1, 3, 2, 0, 4]).get, ([2, 4, 3, 0, 1]).get, ([3, 4, 1, 0, 2]).get, ([4, 1, 0, 2, 3]).get, ([0, 4, 1, 2, 3]).get, ([3, 0, 4, 1, 2]).get, ([0, 1, 3, 2, 4]).get, ([2, 3, 1, 0, 4]).get] (by decide) (by decide) (by decide)

def g357p3 : Rule (edge g357) :=
  labelled_rule g357 g1 g358 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg358) (by decide) (by decide)

theorem boundg357 : Universal (edge g357) 7 :=
  by_window ([g357p0, g357p3] : List (Rule (edge g357))).get 7 0 3 (by decide) (by decide)

theorem boundg356 : Universal (edge g356) 12 :=
  combine_pieces g356 g39 g357 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 7 (by exact @boundg39) (by exact @boundg357) (by decide) (by decide)

def g354p4 : Rule (edge g354) :=
  labelled_rule g354 g356 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg356) (by exact @boundg1) (by decide) (by decide)

def g359 : Edges 10 := [(0,1), (0,2), (3,2), (3,4), (3,5), (3,6), (7,3), (8,0), (9,0)]

noncomputable def middle63grade : Fin 10 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle63 : PortOrder.Middle (edge g359) 14 4 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g359) middle63grade 14 4 7 {3}
    [(2,3,true,0), (4,3,true,0), (0,2,false,0), (1,0,true,0), (5,3,true,0), (6,3,true,0), (8,0,false,0), (9,0,false,0), (7,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g359) (edge g37) middle63grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g360 : Edges 8 := [(0,1), (0,2), (6,0), (7,0)]

theorem boundg360 : Universal (edge g360) 8 :=
  combine_pieces g360 g90 g25 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4]).get
    7 3 (by exact @boundg90) (by exact @boundg25) (by decide) (by decide)

def g359p3 : Rule (edge g359) :=
  labelled_rule g359 g37 g360 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg37) (by exact @boundg360) (by decide) (by decide)

def g361 : Edges 9 := [(0,1), (2,3), (2,4), (2,5), (6,2), (7,0), (8,0)]

theorem boundg361 : Universal (edge g361) 10 :=
  combine_pieces g361 g39 g241 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3]).get
    7 5 (by exact @boundg39) (by exact @boundg241) (by decide) (by decide)

def g359p2 : Rule (edge g359) :=
  labelled_rule g359 g361 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg361) (by exact @boundg1) (by decide) (by decide)

def g362 : Edges 9 := [(0,1), (0,2), (3,2), (3,4), (3,5), (3,6), (7,3), (8,0)]

noncomputable def middle64grade : Fin 9 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle64 : PortOrder.Middle (edge g362) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g362) middle64grade 13 5 6 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (0,2,false,0), (1,0,true,0), (6,3,true,0), (7,3,false,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g362) (edge g37) middle64grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g362p2 : Rule (edge g362) :=
  labelled_rule g362 g48 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg48) (by exact @boundg1) (by decide) (by decide)

def g363 : Edges 7 := [(0,1), (0,2), (6,0)]

theorem boundg363 : Universal (edge g363) 7 :=
  combine_pieces g363 g56 g25 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3]).get
    5 3 (by exact @boundg56) (by exact @boundg25) (by decide) (by decide)

def g362p3 : Rule (edge g362) :=
  labelled_rule g362 g37 g363 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg37) (by exact @boundg363) (by decide) (by decide)

def g364 : Edges 8 := [(0,1), (0,2), (3,2), (3,4), (3,5), (3,6), (7,0)]

noncomputable def middle65grade : Fin 8 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0]).get

theorem middle65 : PortOrder.Middle (edge g364) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g364) middle65grade 12 5 6 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (0,2,false,0), (1,0,true,0), (6,3,true,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g364) (edge g37) middle65grade {3} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g364p2 : Rule (edge g364) :=
  labelled_rule g364 g79 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg79) (by exact @boundg1) (by decide) (by decide)

def g364p3 : Rule (edge g364) :=
  labelled_rule g364 g1 g363 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg363) (by decide) (by decide)

theorem boundg364 : Universal (edge g364) 12 :=
  ScoreSeed.by_scores ([g364p2, g364p3] : List (Rule (edge g364))).get 12 5 6 (by decide) middle65

def g362p7 : Rule (edge g362) :=
  labelled_rule g362 g1 g364 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 12 (by exact @boundg1) (by exact @boundg364) (by decide) (by decide)

theorem boundg362 : Universal (edge g362) 13 :=
  ScoreSeed.by_scores ([g362p2, g362p3, g362p7] : List (Rule (edge g362))).get 13 5 6 (by decide) middle64

def g359p8 : Rule (edge g359) :=
  labelled_rule g359 g1 g362 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 13 (by exact @boundg1) (by exact @boundg362) (by decide) (by decide)

theorem boundg359 : Universal (edge g359) 14 :=
  ScoreSeed.by_scores ([g359p3, g359p2, g359p8] : List (Rule (edge g359))).get 14 4 7 (by decide) middle63

def g354p2 : Rule (edge g354) :=
  labelled_rule g354 g37 g359 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 14 (by exact @boundg37) (by exact @boundg359) (by decide) (by decide)

def g365 : Edges 11 := [(0,1), (0,3), (2,1), (4,3), (4,5), (4,6), (4,7), (8,4), (9,0), (10,0)]

noncomputable def middle66grade : Fin 11 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle66 : PortOrder.Middle (edge g365) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g365) middle66grade 16 6 8 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,false,0), (9,0,false,0), (10,0,false,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g365) (edge g37) middle66grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g366 : Edges 10 := [(0,1), (2,1), (3,4), (3,5), (3,6), (7,3), (8,0), (9,0)]

theorem boundg366 : Universal (edge g366) 10 :=
  combine_pieces g366 g39 g358 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 5 (by exact @boundg39) (by exact @boundg358) (by decide) (by decide)

def g365p3 : Rule (edge g365) :=
  labelled_rule g365 g366 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg366) (by exact @boundg1) (by decide) (by decide)

def g367 : Edges 9 := [(0,1), (0,3), (2,1), (7,0), (8,0)]

theorem boundg367 : Universal (edge g367) 9 :=
  combine_pieces g367 g352 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5]).get
    7 3 (by exact @boundg352) (by exact @boundg25) (by decide) (by decide)

def g365p4 : Rule (edge g365) :=
  labelled_rule g365 g37 g367 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg37) (by exact @boundg367) (by decide) (by decide)

def g365p2 : Rule (edge g365) :=
  labelled_rule g365 g1 g359 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg1) (by exact @boundg359) (by decide) (by decide)

theorem boundg365 : Universal (edge g365) 16 :=
  ScoreSeed.by_scores ([g365p3, g365p4, g365p2] : List (Rule (edge g365))).get 16 6 8 (by decide) middle66

def g354p3 : Rule (edge g354) :=
  labelled_rule g354 g1 g365 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg1) (by exact @boundg365) (by decide) (by decide)

theorem boundg354 : Universal (edge g354) 17 :=
  ScoreSeed.by_scores ([g354p0, g354p4, g354p2, g354p3] : List (Rule (edge g354))).get 17 5 8 (by decide) middle62

def g346p3 : Rule (edge g346) :=
  labelled_rule g346 g1 g354 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg1) (by exact @boundg354) (by decide) (by decide)

theorem boundg346 : Universal (edge g346) 19 :=
  ScoreSeed.by_scores ([g346p6, g346p1, g346p3] : List (Rule (edge g346))).get 19 6 10 (by decide) (PortOrder.turn_middle (D:=edge g346) (E:=edge g347) (by decide) middle61 (by decide))

def g325p5 : Rule (edge g325) :=
  labelled_rule g325 g346 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg346) (by exact @boundg1) (by decide) (by decide)

theorem boundg325 : Universal (edge g325) 21 :=
  ScoreSeed.by_scores ([g325p7, g325p1, g325p3, g325p5] : List (Rule (edge g325))).get 21 8 11 (by decide) middle56

def g301p3 : Rule (edge g301) :=
  labelled_rule g301 g1 g325 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg1) (by exact @boundg325) (by decide) (by decide)

def g368 : Edges 14 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,7), (12,0), (13,0)]

def g369 : Edges 14 := [(0,12), (0,13), (1,0), (1,2), (2,3), (2,4), (2,5), (6,0), (6,7), (7,11), (8,7), (9,7), (10,7)]

noncomputable def middle67grade : Fin 14 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle67 : PortOrder.Middle (edge g369) 21 9 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g369) middle67grade 21 9 14 {0}
    [(1,0,false,0), (6,0,false,0), (7,6,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (2,1,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (12,0,true,0), (13,0,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g369) (edge g37) middle67grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 14 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g370 : Edges 12 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (10,0), (11,0)]

def g371 : Edges 9 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,0)]

def g372 : Edges 9 := [(0,7), (0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (6,0)]

noncomputable def middle68grade : Fin 9 → ℕ := ([6, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle68 : PortOrder.Middle (edge g372) 12 5 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g372) middle68grade 12 5 8 {0}
    [(1,0,false,0), (6,0,false,0), (2,1,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,0,true,0), (8,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g372) (edge g37) middle68grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 8 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g373 : Edges 6 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg373 : Universal (edge g373) 7 :=
  combine_pieces g373 g284 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    7 1 (by exact @boundg284) (by exact @boundg37) (by decide) (by decide)

def g371p0 : Rule (edge g371) :=
  labelled_rule g371 g9 g373 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 7 (by exact @boundg9) (by exact @boundg373) (by decide) (by decide)

def g374 : Edges 8 := [(0,5), (2,1), (3,1), (4,1), (6,0), (7,0)]

theorem boundg374 : Universal (edge g374) 9 :=
  combine_pieces g374 g120 g241 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3]).get
    6 5 (by exact @boundg120) (by exact @boundg241) (by decide) (by decide)

def g371p1 : Rule (edge g371) :=
  labelled_rule g371 g374 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @boundg374) (by exact @boundg1) (by decide) (by decide)

def g375 : Edges 8 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0)]

def g375p0 : Rule (edge g375) :=
  labelled_rule g375 g37 g373 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 7 (by exact @boundg37) (by exact @boundg373) (by decide) (by decide)

def g375p2 : Rule (edge g375) :=
  labelled_rule g375 g25 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 5 (by exact @boundg25) (by exact @boundg56) (by decide) (by decide)

def g376 : Edges 7 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,0)]

noncomputable def middle69grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle69 : PortOrder.Middle (edge g376) 9 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g376) middle69grade 9 3 4 {0}
    [(1,0,true,0), (5,0,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g376) (edge g37) middle69grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g376p0 : Rule (edge g376) :=
  labelled_rule g376 g37 g350 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg37) (by exact @boundg350) (by decide) (by decide)

def g377 : Edges 6 := [(0,4), (2,1), (3,1), (5,0)]

theorem boundg377 : Universal (edge g377) 6 :=
  combine_pieces g377 g14 g49 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2]).get
    4 3 (by exact @boundg14) (by exact @boundg49) (by decide) (by decide)

def g376p1 : Rule (edge g376) :=
  labelled_rule g376 g377 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg377) (by exact @boundg1) (by decide) (by decide)

def g376p3 : Rule (edge g376) :=
  labelled_rule g376 g1 g315 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg1) (by exact @boundg315) (by decide) (by decide)

theorem boundg376 : Universal (edge g376) 9 :=
  ScoreSeed.by_scores ([g376p0, g376p1, g376p3] : List (Rule (edge g376))).get 9 3 4 (by decide) middle69

def g375p3 : Rule (edge g375) :=
  labelled_rule g375 g1 g376 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg1) (by exact @boundg376) (by decide) (by decide)

theorem boundg375 : Universal (edge g375) 10 :=
  by_window ([g375p0, g375p2, g375p3] : List (Rule (edge g375))).get 10 0 5 (by decide) (by decide)

def g371p7 : Rule (edge g371) :=
  labelled_rule g371 g1 g375 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg375) (by decide) (by decide)

theorem boundg371 : Universal (edge g371) 12 :=
  ScoreSeed.by_scores ([g371p0, g371p1, g371p7] : List (Rule (edge g371))).get 12 3 6 (by decide) (PortOrder.turn_middle (D:=edge g371) (E:=edge g372) (by decide) middle68 (by decide))

theorem boundg370 : Universal (edge g370) 12 :=
  combine_pieces g370 g371 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8]).get
    12 3 (by exact @boundg371) (by exact @boundg25) (by decide) (by decide)

def g368p7 : Rule (edge g368) :=
  labelled_rule g368 g37 g370 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11)]).get
    1 12 (by exact @boundg37) (by exact @boundg370) (by decide) (by decide)

def g368p1 : Rule (edge g368) :=
  labelled_rule g368 g317 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg317) (by exact @boundg1) (by decide) (by decide)

def g368p3 : Rule (edge g368) :=
  labelled_rule g368 g1 g346 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg1) (by exact @boundg346) (by decide) (by decide)

theorem boundg368 : Universal (edge g368) 21 :=
  ScoreSeed.by_scores ([g368p7, g368p1, g368p3] : List (Rule (edge g368))).get 21 6 11 (by decide) (PortOrder.turn_middle (D:=edge g368) (E:=edge g369) (by decide) middle67 (by decide))

def g301p6 : Rule (edge g301) :=
  labelled_rule g301 g368 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg368) (by exact @boundg1) (by decide) (by decide)

theorem boundg301 : Universal (edge g301) 24 :=
  ScoreSeed.by_scores ([g301p8, g301p1, g301p3, g301p6] : List (Rule (edge g301))).get 24 9 13 (by decide) middle50

def g289p3 : Rule (edge g289) :=
  labelled_rule g289 g1 g301 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg1) (by exact @boundg301) (by decide) (by decide)

theorem case028387620 : Universal (edge g289) 30 :=
  PortOrder.by_crossing ([g289p9, g289p3] : List (Rule (edge g289))).get ([a12] : List (PortOrder.Rule (edge g289))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles028387620 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 6 5 1) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,true),(0 : Fin 6)⟩, .inr ⟨(false,true),(1 : Fin 6)⟩, .inr ⟨(false,true),(2 : Fin 6)⟩, .inr ⟨(false,true),(3 : Fin 6)⟩, .inr ⟨(false,true),(4 : Fin 6)⟩, .inr ⟨(false,true),(5 : Fin 6)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def record028387620 (body : ∀ p,Universal (edge ((PortOrder.forests g9 g290 g291 g37) p)) ((PortOrder.four 2 9 8 1) p)) : PortOrder.Rule (edge g289) :=
  PortOrder.labelled g289 (PortOrder.four 2 6 5 1) (PortOrder.four 2 9 8 1) (PortOrder.four 13 9 14 14) (PortOrder.forests g9 g290 g291 g37) body roles028387620 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g289.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g290 g291 g37) p)) (roles028387620 e.1) (roles028387620 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry028387620 : PortOrder.Entry where
  id := "c16-028387620"
  tree := g289
  left := 0
  right := 1
  size := (PortOrder.four 2 6 5 1)
  budget := (PortOrder.four 2 9 8 1)
  pieces := (PortOrder.forests g9 g290 g291 g37)
  marked := fun body => PortOrder.on_balanced_arc (record028387620 body) 0 1 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 13 9 14 14) p ≤ 14; decide)
  universal := by exact @case028387620

def g378 : Edges 16 := [(0,1), (0,8), (1,7), (2,1), (3,2), (4,2), (5,2), (6,2), (9,8), (9,10), (9,11), (12,9), (13,9), (14,0), (15,0)]

def g379 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (5,1)]

def g379p1 : Rule (edge g379) :=
  labelled_rule g379 g9 g25 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg9) (by exact @boundg25) (by decide) (by decide)

theorem boundg379 : Universal (edge g379) 9 :=
  by_window ([g379p1] : List (Rule (edge g379))).get 9 2 3 (by decide) (by decide)

noncomputable def a13roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 6 5 1) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,true),(0 : Fin 6)⟩, .inr ⟨(false,true),(1 : Fin 6)⟩, .inr ⟨(false,true),(2 : Fin 6)⟩, .inr ⟨(false,true),(3 : Fin 6)⟩, .inr ⟨(false,true),(4 : Fin 6)⟩, .inr ⟨(false,true),(5 : Fin 6)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g378) :=
  PortOrder.labelled g378 (PortOrder.four 2 6 5 1) (PortOrder.four 2 9 8 1) (PortOrder.four 13 9 14 14)
    (PortOrder.forests g9 g379 g291 g37) (PortOrder.four_bounds g9 g379 g291 g37 (by exact @boundg9) (by exact @boundg379) (by exact @boundg291) (by exact @boundg37))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g378.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g379 g291 g37) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked028387621 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 1=y ∧ ∀ u v,edge g378 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a13 0 1 rfl rfl (by decide) R ht x y xy dx dy

def g380 : Edges 15 := [(0,1), (1,7), (2,1), (3,2), (4,2), (5,2), (6,2), (8,9), (8,10), (11,8), (12,8), (13,0), (14,0)]

def g381 : Edges 10 := [(0,1), (1,7), (2,1), (3,2), (4,2), (5,2), (6,2), (8,0), (9,0)]

def g381p2 : Rule (edge g381) :=
  labelled_rule g381 g2 g332 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 6 (by exact @boundg2) (by exact @boundg332) (by decide) (by decide)

def g381p0 : Rule (edge g381) :=
  labelled_rule g381 g9 g298 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 10 (by exact @boundg9) (by exact @boundg298) (by decide) (by decide)

def g382 : Edges 9 := [(0,1), (1,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,0)]

def g382p2 : Rule (edge g382) :=
  labelled_rule g382 g25 g332 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 6 (by exact @boundg25) (by exact @boundg332) (by decide) (by decide)

def g383 : Edges 8 := [(0,1), (1,6), (2,1), (3,2), (4,2), (5,2), (7,0)]

def g383p1 : Rule (edge g383) :=
  labelled_rule g383 g288 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5]).get
    6 1 (by exact @boundg288) (by exact @boundg37) (by decide) (by decide)

def g383p2 : Rule (edge g383) :=
  labelled_rule g383 g25 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg25) (by exact @boundg40) (by decide) (by decide)

theorem boundg383 : Universal (edge g383) 10 :=
  by_window ([g383p1, g383p2] : List (Rule (edge g383))).get 10 3 1 (by decide) (by decide)

def g382p7 : Rule (edge g382) :=
  labelled_rule g382 g1 g383 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg383) (by decide) (by decide)

def g382p0 : Rule (edge g382) :=
  labelled_rule g382 g9 g119 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 8 (by exact @boundg9) (by exact @boundg119) (by decide) (by decide)

theorem boundg382 : Universal (edge g382) 12 :=
  by_window ([g382p2, g382p7, g382p0] : List (Rule (edge g382))).get 12 0 6 (by decide) (by decide)

def g381p3 : Rule (edge g381) :=
  labelled_rule g381 g1 g382 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg1) (by exact @boundg382) (by decide) (by decide)

theorem boundg381 : Universal (edge g381) 14 :=
  by_window ([g381p2, g381p0, g381p3] : List (Rule (edge g381))).get 14 0 6 (by decide) (by decide)

theorem boundg380 : Universal (edge g380) 17 :=
  combine_pieces g380 g381 g90 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8, .inl 9]).get
    14 7 (by exact @boundg381) (by exact @boundg90) (by decide) (by decide)

def g378p8 : Rule (edge g378) :=
  labelled_rule g378 g380 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg380) (by exact @boundg1) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch
