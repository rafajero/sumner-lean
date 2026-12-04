import Sumner_PilotChildren08

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g317p3 : Rule (edge g317) :=
  labelled_rule g317 g10 g315 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg10) (by exact @boundg315) (by decide) (by decide)

theorem boundg317 : Universal (edge g317) 19 :=
  ScoreSeed.by_scores ([g317p0, g317p1, g317p3] : List (Rule (edge g317))).get 19 7 10 (by decide) middle79

def g296p4 : Rule (edge g296) :=
  labelled_rule g296 g317 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg317) (by exact @boundg10) (by decide) (by decide)

theorem boundg296 : Universal (edge g296) 21 :=
  ScoreSeed.by_scores ([g296p0, g296p1, g296p3, g296p4] : List (Rule (edge g296))).get 21 9 11 (by decide) middle72

def g293p3 : Rule (edge g293) :=
  labelled_rule g293 g296 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg296) (by exact @boundg10) (by decide) (by decide)

def g319 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,1)]

noncomputable def middle80grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle80 : PortOrder.Middle (edge g319) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g319) middle80grade 21 9 11 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (13,1,false,0), (3,2,true,0), (11,5,true,0), (12,0,false,0), (4,1,true,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g319) (edge g2) middle80grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g320 : Edges 12 := [(0,3), (1,0), (1,2), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg320 : Universal (edge g320) 12 :=
  combine_pieces g320 g93 g257 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    11 5 (by exact @boundg93) (by exact @boundg257) (by decide) (by decide)

def g319p0 : Rule (edge g319) :=
  labelled_rule g319 g2 g320 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg2) (by exact @boundg320) (by decide) (by decide)

def g321 : Edges 12 := [(0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

theorem boundg321 : Universal (edge g321) 12 :=
  combine_pieces g321 g43 g176 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 2]).get
    12 3 (by exact @boundg43) (by exact @boundg176) (by decide) (by decide)

def g319p1 : Rule (edge g319) :=
  labelled_rule g319 g321 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 1 (by exact @boundg321) (by exact @boundg2) (by decide) (by decide)

def g322 : Edges 13 := [(0,1), (0,4), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,1)]

theorem boundg322 : Universal (edge g322) 17 :=
  combine_pieces g322 g302 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 1 (by exact @boundg302) (by exact @boundg2) (by decide) (by decide)

def g319p2 : Rule (edge g319) :=
  labelled_rule g319 g10 g322 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @boundg10) (by exact @boundg322) (by decide) (by decide)

def g319p3 : Rule (edge g319) :=
  labelled_rule g319 g299 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg299) (by exact @boundg10) (by decide) (by decide)

theorem boundg319 : Universal (edge g319) 21 :=
  ScoreSeed.by_scores ([g319p0, g319p1, g319p2, g319p3] : List (Rule (edge g319))).get 21 9 11 (by decide) middle80

def g293p4 : Rule (edge g293) :=
  labelled_rule g293 g10 g319 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg10) (by exact @boundg319) (by decide) (by decide)

theorem boundg293 : Universal (edge g293) 23 :=
  ScoreSeed.by_scores ([g293p1, g293p0, g293p3, g293p4] : List (Rule (edge g293))).get 23 10 13 (by decide) middle71

def g245p3 : Rule (edge g245) :=
  labelled_rule g245 g293 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg293) (by exact @boundg10) (by decide) (by decide)

def g323 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (14,1)]

noncomputable def middle81grade : Fin 15 → ℕ := ([0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle81 : PortOrder.Middle (edge g323) 23 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g323) middle81grade 23 10 13 {1}
    [(0,1,false,0), (2,1,false,0), (14,1,false,0), (6,0,true,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (13,0,false,0), (12,6,true,0), (11,7,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g323) (edge g2) middle81grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g324 : Edges 13 := [(0,4), (1,2), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg324 : Universal (edge g324) 13 :=
  combine_pieces g324 g43 g259 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 3]).get
    12 4 (by exact @boundg43) (by exact @boundg259) (by decide) (by decide)

def g323p1 : Rule (edge g323) :=
  labelled_rule g323 g324 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 1 (by exact @boundg324) (by exact @boundg2) (by decide) (by decide)

def g325 : Edges 13 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,10), (11,0), (12,1)]

theorem boundg325 : Universal (edge g325) 14 :=
  combine_pieces g325 g289 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg289) (by exact @boundg7) (by decide) (by decide)

def g323p7 : Rule (edge g323) :=
  labelled_rule g323 g2 g325 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg2) (by exact @boundg325) (by decide) (by decide)

def g326 : Edges 14 := [(0,1), (0,5), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,1)]

theorem boundg326 : Universal (edge g326) 17 :=
  combine_pieces g326 g302 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 2 (by exact @boundg302) (by exact @boundg8) (by decide) (by decide)

def g323p2 : Rule (edge g323) :=
  labelled_rule g323 g10 g326 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg10) (by exact @boundg326) (by decide) (by decide)

def g323p3 : Rule (edge g323) :=
  labelled_rule g323 g319 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg319) (by exact @boundg10) (by decide) (by decide)

theorem boundg323 : Universal (edge g323) 23 :=
  ScoreSeed.by_scores ([g323p1, g323p7, g323p2, g323p3] : List (Rule (edge g323))).get 23 10 13 (by decide) middle81

def g245p5 : Rule (edge g245) :=
  labelled_rule g245 g10 g323 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 23 (by exact @boundg10) (by exact @boundg323) (by decide) (by decide)

theorem boundg245 : Universal (edge g245) 25 :=
  ScoreSeed.by_scores ([g245p1, g245p8, g245p3, g245p5] : List (Rule (edge g245))).get 25 11 14 (by decide) middle57

def g242p3 : Rule (edge g242) :=
  labelled_rule g242 g245 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 0 (by exact @boundg245) (by exact @boundg10) (by decide) (by decide)

def g327 : Edges 8 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1), (7,0)]

noncomputable def middle82grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle82 : PortOrder.Middle (edge g327) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g327) middle82grade 11 4 5 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (6,0,true,0), (7,0,false,0), (5,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g327) (edge g2) middle82grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g328 : Edges 6 := [(0,4), (5,0)]

theorem boundg328 : Universal (edge g328) 6 :=
  combine_pieces g328 g30 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2]).get
    3 3 (by exact @boundg30) (by exact @boundg7) (by decide) (by decide)

def g327p1 : Rule (edge g327) :=
  labelled_rule g327 g2 g328 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg328) (by decide) (by decide)

def g327p0 : Rule (edge g327) :=
  labelled_rule g327 g244 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5]).get
    7 1 (by exact @boundg244) (by exact @boundg2) (by decide) (by decide)

def g327p2 : Rule (edge g327) :=
  labelled_rule g327 g251 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg251) (by exact @boundg10) (by decide) (by decide)

def g329 : Edges 7 := [(0,5), (1,0), (1,2), (1,3), (1,4), (6,0)]

noncomputable def middle83grade : Fin 7 → ℕ := ([0, 5, 0, 0, 0, 0, 0]).get

theorem middle83 : PortOrder.Middle (edge g329) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g329) middle83grade 10 4 5 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,true,0), (6,0,false,0), (4,1,true,0), (5,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g329) (edge g2) middle83grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g329p1 : Rule (edge g329) :=
  labelled_rule g329 g10 g328 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg10) (by exact @boundg328) (by decide) (by decide)

def g330 : Edges 5 := [(0,1), (0,2), (0,3)]

theorem boundg330 : Universal (edge g330) 6 :=
  combine_pieces g330 g49 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    6 1 (by exact @boundg49) (by exact @boundg2) (by decide) (by decide)

def g329p0 : Rule (edge g329) :=
  labelled_rule g329 g330 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4]).get
    6 1 (by exact @boundg330) (by exact @boundg2) (by decide) (by decide)

def g329p2 : Rule (edge g329) :=
  labelled_rule g329 g258 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg258) (by exact @boundg10) (by decide) (by decide)

theorem boundg329 : Universal (edge g329) 10 :=
  ScoreSeed.by_scores ([g329p1, g329p0, g329p2] : List (Rule (edge g329))).get 10 4 5 (by decide) middle83

def g327p5 : Rule (edge g327) :=
  labelled_rule g327 g10 g329 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg10) (by exact @boundg329) (by decide) (by decide)

theorem boundg327 : Universal (edge g327) 11 :=
  ScoreSeed.by_scores ([g327p1, g327p0, g327p2, g327p5] : List (Rule (edge g327))).get 11 4 5 (by decide) middle82

noncomputable def a4roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 8 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g242) :=
  PortOrder.labelled g242 (PortOrder.four 1 8 5 1) (PortOrder.four 1 11 7 1) (PortOrder.four 14 11 15 15)
    (PortOrder.forests g2 g327 g4 g2) (PortOrder.four_bounds g2 g327 g4 g2 (by exact @boundg2) (by exact @boundg327) (by exact @boundg4) (by exact @boundg2))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g242.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g327 g4 g2) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case1In : Universal (edge g242) 32 :=
  PortOrder.by_crossing ([g242p1, g242p3] : List (Rule (edge g242))).get ([a4] : List (PortOrder.Rule (edge g242))).get 32 16 (by decide) (by decide) (by decide)

def g331 : Edges 17 := [(0,1), (0,8), (1,7), (1,16), (2,1), (2,3), (2,4), (2,5), (6,2), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9), (15,0)]

def g332 : Edges 15 := [(0,1), (1,7), (1,14), (2,1), (2,3), (2,4), (2,5), (6,2), (8,9), (8,10), (8,11), (12,8), (13,0)]

def g333 : Edges 10 := [(0,1), (1,7), (1,9), (2,1), (2,3), (2,4), (2,5), (6,2), (8,0)]

def g333p1 : Rule (edge g333) :=
  labelled_rule g333 g44 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inr (.inl 1)]).get
    7 2 (by exact @boundg44) (by exact @boundg8) (by decide) (by decide)

def g334 : Edges 9 := [(0,1), (1,6), (1,8), (2,1), (2,3), (2,4), (5,2), (7,0)]

def g334p1 : Rule (edge g334) :=
  labelled_rule g334 g26 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inr (.inl 1)]).get
    6 2 (by exact @boundg26) (by exact @boundg8) (by decide) (by decide)

def g335 : Edges 8 := [(0,1), (1,5), (1,7), (2,1), (2,3), (4,2), (6,0)]

def g335p1 : Rule (edge g335) :=
  labelled_rule g335 g29 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inr (.inl 1)]).get
    5 2 (by exact @boundg29) (by exact @boundg8) (by decide) (by decide)

def g336 : Edges 7 := [(0,1), (1,6), (2,1), (2,3), (4,2), (5,0)]

noncomputable def middle84grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle84 : PortOrder.Middle (edge g336) 8 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g336) middle84grade 8 3 4 {1}
    [(0,1,false,0), (2,1,false,0), (3,2,true,0), (5,0,false,0), (4,2,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g336) (edge g2) middle84grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g336p0 : Rule (edge g336) :=
  labelled_rule g336 g2 g20 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg20) (by decide) (by decide)

def g336p1 : Rule (edge g336) :=
  labelled_rule g336 g29 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0)]).get
    5 1 (by exact @boundg29) (by exact @boundg2) (by decide) (by decide)

def g337 : Edges 6 := [(0,1), (1,5), (2,1), (3,2), (4,0)]

noncomputable def middle85grade : Fin 6 → ℕ := ([0, 3, 0, 0, 0, 0]).get

theorem middle85 : PortOrder.Middle (edge g337) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g337) middle85grade 7 3 3 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,false,0), (3,2,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g337) (edge g2) middle85grade {1} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g337p0 : Rule (edge g337) :=
  labelled_rule g337 g2 g32 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg32) (by decide) (by decide)

def g337p1 : Rule (edge g337) :=
  labelled_rule g337 g33 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0)]).get
    4 1 (by exact @boundg33) (by exact @boundg2) (by decide) (by decide)

def g338 : Edges 5 := [(0,1), (1,4), (2,1), (3,0)]

theorem boundg338 : Universal (edge g338) 5 :=
  PortSmall.certified g338 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 0, 3]).get, ([1, 3, 2, 0, 4]).get, ([0, 1, 3, 4, 2]).get, ([1, 2, 0, 3, 4]).get, ([0, 1, 3, 2, 4]).get, ([0, 4, 3, 2, 1]).get] (by decide) (by decide) (by decide)

def g337p3 : Rule (edge g337) :=
  labelled_rule g337 g10 g338 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg338) (by decide) (by decide)

def g337p5 : Rule (edge g337) :=
  labelled_rule g337 g35 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ())]).get
    5 0 (by exact @boundg35) (by exact @boundg10) (by decide) (by decide)

theorem boundg337 : Universal (edge g337) 7 :=
  ScoreSeed.by_scores ([g337p0, g337p1, g337p3, g337p5] : List (Rule (edge g337))).get 7 3 3 (by decide) middle85

def g336p3 : Rule (edge g336) :=
  labelled_rule g336 g337 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg337) (by exact @boundg10) (by decide) (by decide)

def g339 : Edges 6 := [(0,1), (1,5), (2,1), (2,3), (4,0)]

noncomputable def middle86grade : Fin 6 → ℕ := ([0, 3, 0, 0, 0, 0]).get

theorem middle86 : PortOrder.Middle (edge g339) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g339) middle86grade 7 3 3 {1}
    [(0,1,false,0), (2,1,false,0), (3,2,true,0), (4,0,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g339) (edge g2) middle86grade {1} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g339p0 : Rule (edge g339) :=
  labelled_rule g339 g2 g22 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg22) (by decide) (by decide)

def g339p1 : Rule (edge g339) :=
  labelled_rule g339 g37 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0)]).get
    4 1 (by exact @boundg37) (by exact @boundg2) (by decide) (by decide)

def g340 : Edges 5 := [(0,1), (1,4), (3,0)]

def g341 : Edges 4 := [(0,1), (1,3), (2,0)]

theorem boundg341 : Universal (edge g341) 4 :=
  linear g341 ([1, 2, 0, 3]).get (by decide) (by decide)

theorem boundg340 : Universal (edge g340) 5 :=
  combine_pieces g340 g341 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3]).get
    4 1 (by exact @boundg341) (by exact @boundg2) (by decide) (by decide)

def g339p2 : Rule (edge g339) :=
  labelled_rule g339 g10 g340 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg340) (by decide) (by decide)

def g339p3 : Rule (edge g339) :=
  labelled_rule g339 g338 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    5 0 (by exact @boundg338) (by exact @boundg10) (by decide) (by decide)

theorem boundg339 : Universal (edge g339) 7 :=
  ScoreSeed.by_scores ([g339p0, g339p1, g339p2, g339p3] : List (Rule (edge g339))).get 7 3 3 (by decide) middle86

def g336p4 : Rule (edge g336) :=
  labelled_rule g336 g10 g339 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg10) (by exact @boundg339) (by decide) (by decide)

theorem boundg336 : Universal (edge g336) 8 :=
  ScoreSeed.by_scores ([g336p0, g336p1, g336p3, g336p4] : List (Rule (edge g336))).get 8 3 4 (by decide) middle84

def g335p5 : Rule (edge g335) :=
  labelled_rule g335 g336 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6]).get
    8 0 (by exact @boundg336) (by exact @boundg10) (by decide) (by decide)

theorem boundg335 : Universal (edge g335) 10 :=
  by_window ([g335p1, g335p5] : List (Rule (edge g335))).get 10 5 0 (by decide) (by decide)

def g334p3 : Rule (edge g334) :=
  labelled_rule g334 g335 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg335) (by exact @boundg10) (by decide) (by decide)

theorem boundg334 : Universal (edge g334) 12 :=
  by_window ([g334p1, g334p3] : List (Rule (edge g334))).get 12 6 0 (by decide) (by decide)

def g333p3 : Rule (edge g333) :=
  labelled_rule g333 g334 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg334) (by exact @boundg10) (by decide) (by decide)

theorem boundg333 : Universal (edge g333) 14 :=
  by_window ([g333p1, g333p3] : List (Rule (edge g333))).get 14 7 0 (by decide) (by decide)

theorem boundg332 : Universal (edge g332) 17 :=
  combine_pieces g332 g333 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8, .inl 9]).get
    14 7 (by exact @boundg333) (by exact @boundg4) (by decide) (by decide)

def g331p8 : Rule (edge g331) :=
  labelled_rule g331 g332 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 0), .inl 13, .inl 14]).get
    17 1 (by exact @boundg332) (by exact @boundg2) (by decide) (by decide)

def g342 : Edges 15 := [(0,1), (0,8), (1,7), (1,14), (2,1), (2,3), (2,4), (2,5), (6,2), (8,12), (13,0)]

def g343 : Edges 12 := [(0,1), (0,8), (1,7), (1,11), (2,1), (2,3), (2,4), (2,5), (6,2), (8,9), (10,0)]

noncomputable def middle87grade : Fin 12 → ℕ := ([0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle87 : PortOrder.Middle (edge g343) 17 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g343) middle87grade 17 8 9 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (7,1,true,0), (8,0,true,0), (10,0,false,0), (9,8,true,0), (11,1,true,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g343) (edge g2) middle87grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g344 : Edges 9 := [(0,6), (1,2), (1,3), (1,4), (5,1), (6,7), (8,0)]

theorem boundg344 : Universal (edge g344) 9 :=
  combine_pieces g344 g4 g11 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3]).get
    7 4 (by exact @boundg4) (by exact @boundg11) (by decide) (by decide)

def g343p1 : Rule (edge g343) :=
  labelled_rule g343 g344 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inr (.inl 1)]).get
    9 2 (by exact @boundg344) (by exact @boundg8) (by decide) (by decide)

def g345 : Edges 10 := [(0,1), (0,6), (1,5), (1,9), (6,7), (8,0)]

def g346 : Edges 7 := [(0,1), (0,3), (1,2), (1,6), (3,4), (5,0)]

def g346p1 : Rule (edge g346) :=
  labelled_rule g346 g11 g8 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inr (.inl 1)]).get
    4 2 (by exact @boundg11) (by exact @boundg8) (by decide) (by decide)

def g347 : Edges 6 := [(0,1), (0,2), (1,5), (2,3), (4,0)]

noncomputable def middle88grade : Fin 6 → ℕ := ([3, 0, 0, 0, 0, 0]).get

theorem middle88 : PortOrder.Middle (edge g347) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g347) middle88grade 7 3 3 {0}
    [(1,0,true,0), (2,0,true,0), (5,1,true,0), (3,2,true,0), (4,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g347) (edge g2) middle88grade {0} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g348 : Edges 4 := [(0,3), (1,2)]

theorem boundg348 : Universal (edge g348) 4 :=
  combine_pieces g348 g9 g9 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @boundg9) (by exact @boundg9) (by decide) (by decide)

def g347p0 : Rule (edge g347) :=
  labelled_rule g347 g2 g348 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg348) (by decide) (by decide)

def g347p1 : Rule (edge g347) :=
  labelled_rule g347 g11 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0)]).get
    4 1 (by exact @boundg11) (by exact @boundg2) (by decide) (by decide)

def g349 : Edges 5 := [(0,1), (0,2), (1,4), (3,0)]

theorem boundg349 : Universal (edge g349) 5 :=
  PortSmall.certified g349 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 0, 3]).get, ([1, 3, 2, 0, 4]).get, ([2, 3, 0, 1, 4]).get, ([0, 2, 1, 4, 3]).get, ([0, 1, 4, 3, 2]).get, ([3, 1, 4, 0, 2]).get] (by decide) (by decide) (by decide)

def g347p3 : Rule (edge g347) :=
  labelled_rule g347 g349 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    5 0 (by exact @boundg349) (by exact @boundg10) (by decide) (by decide)

def g350 : Edges 5 := [(0,1), (0,2), (1,4), (2,3)]

theorem boundg350 : Universal (edge g350) 5 :=
  PortSmall.certified g350 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 3, 4, 2]).get, ([2, 0, 3, 4, 1]).get, ([0, 1, 2, 3, 4]).get, ([3, 0, 4, 1, 2]).get] (by decide) (by decide) (by decide)

def g347p4 : Rule (edge g347) :=
  labelled_rule g347 g10 g350 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg350) (by decide) (by decide)

theorem boundg347 : Universal (edge g347) 7 :=
  ScoreSeed.by_scores ([g347p0, g347p1, g347p3, g347p4] : List (Rule (edge g347))).get 7 3 3 (by decide) middle88

def g346p2 : Rule (edge g346) :=
  labelled_rule g346 g347 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg347) (by exact @boundg10) (by decide) (by decide)

def g351 : Edges 5 := [(0,1), (1,2), (1,4), (3,0)]

def g351p1 : Rule (edge g351) :=
  labelled_rule g351 g14 g8 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inr (.inl 1)]).get
    2 2 (by exact @boundg14) (by exact @boundg8) (by decide) (by decide)

def g351p0 : Rule (edge g351) :=
  labelled_rule g351 g2 g42 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inr (.inl 2)]).get
    1 4 (by exact @boundg2) (by exact @boundg42) (by decide) (by decide)

theorem boundg351 : Universal (edge g351) 6 :=
  by_window ([g351p1, g351p0] : List (Rule (edge g351))).get 6 1 2 (by decide) (by decide)

def g346p3 : Rule (edge g346) :=
  labelled_rule g346 g351 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3, .inl 4]).get
    6 1 (by exact @boundg351) (by exact @boundg2) (by decide) (by decide)

theorem boundg346 : Universal (edge g346) 8 :=
  by_window ([g346p1, g346p2, g346p3] : List (Rule (edge g346))).get 8 4 0 (by decide) (by decide)

theorem boundg345 : Universal (edge g345) 10 :=
  combine_pieces g345 g346 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg346) (by exact @boundg7) (by decide) (by decide)

def g343p2 : Rule (edge g343) :=
  labelled_rule g343 g2 g345 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg345) (by decide) (by decide)

def g352 : Edges 11 := [(0,1), (0,7), (1,6), (1,10), (2,1), (2,3), (2,4), (5,2), (7,8), (9,0)]

def g353 : Edges 11 := [(0,9), (1,0), (1,2), (2,5), (3,2), (4,2), (6,1), (7,0), (8,7), (10,1)]

noncomputable def middle89grade : Fin 11 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle89 : PortOrder.Middle (edge g353) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g353) middle89grade 15 6 7 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (0,1,true,0), (6,1,false,0), (9,0,true,0), (7,0,false,0), (8,7,false,0), (10,1,false,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g353) (edge g2) middle89grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g354 : Edges 9 := [(0,5), (0,8), (1,0), (1,2), (1,3), (4,1), (6,7)]

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
