import Sumner_PilotChildren06

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g225p8 : Rule (edge g225) :=
  labelled_rule g225 g2 g227 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 16 (by exact @boundg2) (by exact @boundg227) (by decide) (by decide)

theorem boundg225 : Universal (edge g225) 27 :=
  ScoreSeed.by_scores ([g225p1, g225p2, g225p3, g225p8] : List (Rule (edge g225))).get 27 11 15 (by decide) middle52

def g141p6 : Rule (edge g141) :=
  labelled_rule g141 g10 g225 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 27 (by exact @boundg10) (by exact @boundg225) (by decide) (by decide)

def g241 : Edges 8 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1)]

theorem boundg241 : Universal (edge g241) 11 :=
  combine_pieces g241 g93 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    11 1 (by exact @boundg93) (by exact @boundg2) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 8 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g141) :=
  PortOrder.labelled g141 (PortOrder.four 1 8 5 1) (PortOrder.four 1 11 7 1) (PortOrder.four 14 11 15 15)
    (PortOrder.forests g2 g241 g4 g2) (PortOrder.four_bounds g2 g241 g4 g2 (by exact @boundg2) (by exact @boundg241) (by exact @boundg4) (by exact @boundg2))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g141.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g241 g4 g2) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case0Out : Universal (edge g141) 32 :=
  PortOrder.by_crossing ([g141p1, g141p2, g141p3, g141p6] : List (Rule (edge g141))).get ([a3] : List (PortOrder.Rule (edge g141))).get 32 16 (by decide) (by decide) (by decide)

def g242 : Edges 17 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9), (15,0), (16,1)]

def g243 : Edges 15 := [(0,6), (1,2), (1,3), (1,4), (5,1), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

def g244 : Edges 6 := [(0,1), (0,2), (0,3), (4,0)]

theorem boundg244 : Universal (edge g244) 7 :=
  combine_pieces g244 g4 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    7 1 (by exact @boundg4) (by exact @boundg2) (by decide) (by decide)

theorem boundg243 : Universal (edge g243) 16 :=
  combine_pieces g243 g43 g244 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 5]).get
    12 7 (by exact @boundg43) (by exact @boundg244) (by decide) (by decide)

def g242p1 : Rule (edge g242) :=
  labelled_rule g242 g243 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 1 (by exact @boundg243) (by exact @boundg2) (by decide) (by decide)

def g245 : Edges 16 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0), (15,1)]

noncomputable def middle57grade : Fin 16 → ℕ := ([0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle57 : PortOrder.Middle (edge g245) 25 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g245) middle57grade 25 11 14 {1}
    [(0,1,false,0), (2,1,false,0), (15,1,false,0), (7,0,true,0), (14,0,false,0), (3,2,true,0), (4,2,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (5,2,false,0), (13,7,true,0), (12,8,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g245) (edge g2) middle57grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g246 : Edges 14 := [(0,5), (1,2), (1,3), (4,1), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

def g247 : Edges 5 := [(0,1), (0,2), (3,0)]

theorem boundg247 : Universal (edge g247) 5 :=
  combine_pieces g247 g18 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    5 1 (by exact @boundg18) (by exact @boundg2) (by decide) (by decide)

theorem boundg246 : Universal (edge g246) 14 :=
  combine_pieces g246 g43 g247 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 4]).get
    12 5 (by exact @boundg43) (by exact @boundg247) (by decide) (by decide)

def g245p1 : Rule (edge g245) :=
  labelled_rule g245 g246 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 1 (by exact @boundg246) (by exact @boundg2) (by decide) (by decide)

def g248 : Edges 14 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,11), (12,0), (13,1)]

def g249 : Edges 11 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,8), (9,0), (10,1)]

noncomputable def middle58grade : Fin 11 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle58 : PortOrder.Middle (edge g249) 15 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g249) middle58grade 15 6 8 {1}
    [(0,1,false,0), (2,1,false,0), (10,1,false,0), (7,0,true,0), (3,2,true,0), (4,2,true,0), (8,7,true,0), (9,0,false,0), (5,2,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g249) (edge g2) middle58grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g250 : Edges 9 := [(0,5), (1,0), (1,2), (1,3), (4,1), (6,7), (8,0)]

def g251 : Edges 7 := [(0,5), (1,0), (1,2), (1,3), (4,1), (6,0)]

noncomputable def middle59grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle59 : PortOrder.Middle (edge g251) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g251) middle59grade 9 4 4 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,true,0), (5,0,true,0), (6,0,false,0), (4,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g251) (edge g2) middle59grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g251p0 : Rule (edge g251) :=
  labelled_rule g251 g247 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4]).get
    5 1 (by exact @boundg247) (by exact @boundg2) (by decide) (by decide)

def g252 : Edges 5 := [(0,3), (4,0)]

theorem boundg252 : Universal (edge g252) 5 :=
  combine_pieces g252 g30 g8 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2]).get
    3 2 (by exact @boundg30) (by exact @boundg8) (by decide) (by decide)

def g251p1 : Rule (edge g251) :=
  labelled_rule g251 g2 g252 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg252) (by decide) (by decide)

def g253 : Edges 6 := [(0,4), (1,0), (1,2), (3,1), (5,0)]

noncomputable def middle60grade : Fin 6 → ℕ := ([3, 0, 0, 0, 0, 0]).get

theorem middle60 : PortOrder.Middle (edge g253) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g253) middle60grade 7 3 3 {0}
    [(4,0,true,0), (1,0,false,0), (2,1,true,0), (5,0,false,0), (3,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g253) (edge g2) middle60grade {0} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g254 : Edges 4 := [(0,1), (2,0)]

theorem boundg254 : Universal (edge g254) 4 :=
  combine_pieces g254 g30 g2 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    3 1 (by exact @boundg30) (by exact @boundg2) (by decide) (by decide)

def g253p0 : Rule (edge g253) :=
  labelled_rule g253 g254 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inl 3]).get
    4 1 (by exact @boundg254) (by exact @boundg2) (by decide) (by decide)

def g255 : Edges 4 := [(0,2), (3,0)]

theorem boundg255 : Universal (edge g255) 4 :=
  combine_pieces g255 g30 g2 ([.inl 0, .inr 0, .inl 1, .inl 2]).get
    3 1 (by exact @boundg30) (by exact @boundg2) (by decide) (by decide)

def g253p1 : Rule (edge g253) :=
  labelled_rule g253 g2 g255 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg255) (by decide) (by decide)

def g256 : Edges 5 := [(0,3), (1,0), (2,1), (4,0)]

theorem boundg256 : Universal (edge g256) 5 :=
  PortSmall.certified g256 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 4, 3, 2, 0]).get, ([1, 3, 2, 4, 0]).get, ([3, 1, 0, 4, 2]).get] (by decide) (by decide) (by decide)

def g253p2 : Rule (edge g253) :=
  labelled_rule g253 g256 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg256) (by exact @boundg10) (by decide) (by decide)

def g257 : Edges 5 := [(0,3), (1,0), (1,2), (4,0)]

theorem boundg257 : Universal (edge g257) 5 :=
  PortSmall.certified g257 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 3, 4, 2, 0]).get, ([3, 0, 1, 4, 2]).get, ([0, 3, 4, 1, 2]).get, ([1, 0, 2, 3, 4]).get, ([2, 1, 4, 3, 0]).get] (by decide) (by decide) (by decide)

def g253p3 : Rule (edge g253) :=
  labelled_rule g253 g10 g257 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg257) (by decide) (by decide)

theorem boundg253 : Universal (edge g253) 7 :=
  ScoreSeed.by_scores ([g253p0, g253p1, g253p2, g253p3] : List (Rule (edge g253))).get 7 3 3 (by decide) middle60

def g251p2 : Rule (edge g251) :=
  labelled_rule g251 g253 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg253) (by exact @boundg10) (by decide) (by decide)

def g258 : Edges 6 := [(0,4), (1,0), (1,2), (1,3), (5,0)]

def g259 : Edges 4 := [(0,1), (0,2)]

theorem boundg259 : Universal (edge g259) 4 :=
  combine_pieces g259 g42 g2 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    4 1 (by exact @boundg42) (by exact @boundg2) (by decide) (by decide)

def g258p0 : Rule (edge g258) :=
  labelled_rule g258 g259 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inl 3]).get
    4 1 (by exact @boundg259) (by exact @boundg2) (by decide) (by decide)

def g258p2 : Rule (edge g258) :=
  labelled_rule g258 g257 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg257) (by exact @boundg10) (by decide) (by decide)

theorem boundg258 : Universal (edge g258) 8 :=
  by_window ([g258p0, g258p2] : List (Rule (edge g258))).get 8 4 0 (by decide) (by decide)

def g251p4 : Rule (edge g251) :=
  labelled_rule g251 g10 g258 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg10) (by exact @boundg258) (by decide) (by decide)

theorem boundg251 : Universal (edge g251) 9 :=
  ScoreSeed.by_scores ([g251p0, g251p1, g251p2, g251p4] : List (Rule (edge g251))).get 9 4 4 (by decide) middle59

theorem boundg250 : Universal (edge g250) 9 :=
  combine_pieces g250 g251 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    9 2 (by exact @boundg251) (by exact @boundg9) (by decide) (by decide)

def g249p0 : Rule (edge g249) :=
  labelled_rule g249 g2 g250 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8)]).get
    1 9 (by exact @boundg2) (by exact @boundg250) (by decide) (by decide)

def g260 : Edges 9 := [(0,5), (1,2), (1,3), (4,1), (5,6), (7,0)]

def g261 : Edges 5 := [(0,1), (1,2), (3,0)]

theorem boundg261 : Universal (edge g261) 5 :=
  combine_pieces g261 g11 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    4 1 (by exact @boundg11) (by exact @boundg2) (by decide) (by decide)

theorem boundg260 : Universal (edge g260) 9 :=
  combine_pieces g260 g18 g261 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4]).get
    5 5 (by exact @boundg18) (by exact @boundg261) (by decide) (by decide)

def g249p1 : Rule (edge g249) :=
  labelled_rule g249 g260 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 1 (by exact @boundg260) (by exact @boundg2) (by decide) (by decide)

def g262 : Edges 10 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,7), (8,0), (9,1)]

noncomputable def middle61grade : Fin 10 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle61 : PortOrder.Middle (edge g262) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g262) middle61grade 14 6 7 {1}
    [(0,1,false,0), (2,1,false,0), (9,1,false,0), (6,0,true,0), (8,0,false,0), (3,2,true,0), (7,6,true,0), (4,2,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g262) (edge g2) middle61grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g263 : Edges 8 := [(0,4), (1,0), (1,2), (3,1), (5,6), (7,0)]

theorem boundg263 : Universal (edge g263) 8 :=
  combine_pieces g263 g253 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5]).get
    7 2 (by exact @boundg253) (by exact @boundg9) (by decide) (by decide)

def g262p0 : Rule (edge g262) :=
  labelled_rule g262 g2 g263 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg263) (by decide) (by decide)

def g264 : Edges 8 := [(0,4), (1,2), (3,1), (4,5), (6,0)]

theorem boundg264 : Universal (edge g264) 8 :=
  combine_pieces g264 g11 g254 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inr 3]).get
    4 4 (by exact @boundg11) (by exact @boundg254) (by decide) (by decide)

def g262p1 : Rule (edge g262) :=
  labelled_rule g262 g264 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg264) (by exact @boundg2) (by decide) (by decide)

def g265 : Edges 9 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,6), (7,0), (8,1)]

noncomputable def middle62grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle62 : PortOrder.Middle (edge g265) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g265) middle62grade 12 5 6 {1}
    [(0,1,false,0), (2,1,false,0), (8,1,false,0), (5,0,true,0), (3,2,false,0), (6,5,true,0), (7,0,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g265) (edge g2) middle62grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g266 : Edges 7 := [(0,3), (1,0), (2,1), (4,5), (6,0)]

theorem boundg266 : Universal (edge g266) 7 :=
  combine_pieces g266 g256 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4]).get
    5 2 (by exact @boundg256) (by exact @boundg9) (by decide) (by decide)

def g265p0 : Rule (edge g265) :=
  labelled_rule g265 g2 g266 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg266) (by decide) (by decide)

def g267 : Edges 7 := [(0,3), (2,1), (3,4), (5,0)]

def g268 : Edges 3 := [(1,0)]

theorem boundg268 : Universal (edge g268) 3 :=
  combine_pieces g268 g14 g2 ([.inl 0, .inl 1, .inr 0]).get
    2 1 (by exact @boundg14) (by exact @boundg2) (by decide) (by decide)

theorem boundg267 : Universal (edge g267) 7 :=
  combine_pieces g267 g11 g268 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inr 2]).get
    4 3 (by exact @boundg11) (by exact @boundg268) (by decide) (by decide)

def g265p1 : Rule (edge g265) :=
  labelled_rule g265 g267 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg267) (by exact @boundg2) (by decide) (by decide)

def g269 : Edges 8 := [(0,1), (0,4), (1,3), (2,1), (4,5), (6,0), (7,1)]

noncomputable def middle63grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle63 : PortOrder.Middle (edge g269) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g269) middle63grade 10 4 5 {1}
    [(0,1,false,0), (2,1,false,0), (7,1,false,0), (4,0,true,0), (5,4,true,0), (6,0,false,0), (3,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g269) (edge g2) middle63grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g270 : Edges 6 := [(0,2), (1,0), (3,4), (5,0)]

def g271 : Edges 4 := [(0,2), (1,0), (3,0)]

def g271p0 : Rule (edge g271) :=
  labelled_rule g271 g8 g2 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inl 1]).get
    2 1 (by exact @boundg8) (by exact @boundg2) (by decide) (by decide)

theorem boundg271 : Universal (edge g271) 5 :=
  by_window ([g271p0] : List (Rule (edge g271))).get 5 2 1 (by decide) (by decide)

theorem boundg270 : Universal (edge g270) 6 :=
  combine_pieces g270 g271 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3]).get
    5 2 (by exact @boundg271) (by exact @boundg9) (by decide) (by decide)

def g269p0 : Rule (edge g269) :=
  labelled_rule g269 g2 g270 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg270) (by decide) (by decide)

def g272 : Edges 6 := [(0,2), (2,3), (4,0)]

theorem boundg272 : Universal (edge g272) 6 :=
  combine_pieces g272 g11 g8 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inr 1]).get
    4 2 (by exact @boundg11) (by exact @boundg8) (by decide) (by decide)

def g269p1 : Rule (edge g269) :=
  labelled_rule g269 g272 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg272) (by exact @boundg2) (by decide) (by decide)

def g273 : Edges 7 := [(0,1), (0,3), (1,2), (3,4), (5,0), (6,1)]

noncomputable def middle64grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle64 : PortOrder.Middle (edge g273) 8 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g273) middle64grade 8 3 4 {1}
    [(0,1,false,0), (6,1,false,0), (3,0,true,0), (4,3,true,0), (5,0,false,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g273) (edge g2) middle64grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g274 : Edges 5 := [(0,1), (2,3), (4,0)]

theorem boundg274 : Universal (edge g274) 5 :=
  combine_pieces g274 g30 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2]).get
    3 2 (by exact @boundg30) (by exact @boundg9) (by decide) (by decide)

def g273p0 : Rule (edge g273) :=
  labelled_rule g273 g2 g274 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg274) (by decide) (by decide)

def g273p1 : Rule (edge g273) :=
  labelled_rule g273 g261 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg261) (by exact @boundg2) (by decide) (by decide)

def g275 : Edges 6 := [(0,1), (0,2), (2,3), (4,0), (5,1)]

noncomputable def middle65grade : Fin 6 → ℕ := ([3, 0, 0, 0, 0, 0]).get

theorem middle65 : PortOrder.Middle (edge g275) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g275) middle65grade 7 3 3 {0}
    [(1,0,true,0), (2,0,true,0), (5,1,false,0), (3,2,true,0), (4,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g275) (edge g2) middle65grade {0} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g275p0 : Rule (edge g275) :=
  labelled_rule g275 g2 g37 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg37) (by decide) (by decide)

def g275p1 : Rule (edge g275) :=
  labelled_rule g275 g261 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg261) (by exact @boundg10) (by decide) (by decide)

def g276 : Edges 4 := [(0,1), (2,0), (3,1)]

def g276p0 : Rule (edge g276) :=
  labelled_rule g276 g2 g14 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inr (.inl 1)]).get
    1 2 (by exact @boundg2) (by exact @boundg14) (by decide) (by decide)

def g276p3 : Rule (edge g276) :=
  labelled_rule g276 g10 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ())]).get
    0 3 (by exact @boundg10) (by exact @boundg30) (by decide) (by decide)

theorem boundg276 : Universal (edge g276) 4 :=
  by_window ([g276p0, g276p3] : List (Rule (edge g276))).get 4 0 2 (by decide) (by decide)

def g275p2 : Rule (edge g275) :=
  labelled_rule g275 g276 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inl 3]).get
    4 1 (by exact @boundg276) (by exact @boundg2) (by decide) (by decide)

def g277 : Edges 5 := [(0,1), (0,2), (2,3), (4,1)]

theorem boundg277 : Universal (edge g277) 5 :=
  PortSmall.certified g277 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 4, 1, 2, 3]).get, ([0, 1, 2, 3, 4]).get, ([0, 3, 1, 4, 2]).get, ([2, 0, 3, 1, 4]).get, ([1, 3, 4, 0, 2]).get, ([4, 0, 1, 3, 2]).get, ([3, 0, 1, 2, 4]).get] (by decide) (by decide) (by decide)

def g275p4 : Rule (edge g275) :=
  labelled_rule g275 g10 g277 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg277) (by decide) (by decide)

theorem boundg275 : Universal (edge g275) 7 :=
  ScoreSeed.by_scores ([g275p0, g275p1, g275p2, g275p4] : List (Rule (edge g275))).get 7 3 3 (by decide) middle65

def g273p2 : Rule (edge g273) :=
  labelled_rule g273 g275 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg275) (by exact @boundg10) (by decide) (by decide)

def g278 : Edges 6 := [(0,1), (0,3), (1,2), (3,4), (5,1)]

noncomputable def middle66grade : Fin 6 → ℕ := ([0, 3, 0, 0, 0, 0]).get

theorem middle66 : PortOrder.Middle (edge g278) 7 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g278) middle66grade 7 3 4 {1}
    [(0,1,false,0), (5,1,false,0), (3,0,true,0), (4,3,true,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g278) (edge g2) middle66grade {1} ([0, 0, 0, 0, 0, 0]).get
    1 3 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g278p0 : Rule (edge g278) :=
  labelled_rule g278 g10 g274 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg274) (by decide) (by decide)

def g279 : Edges 4 := [(0,1), (1,2)]

theorem boundg279 : Universal (edge g279) 4 :=
  combine_pieces g279 g181 g2 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    3 1 (by exact @boundg181) (by exact @boundg2) (by decide) (by decide)

def g278p1 : Rule (edge g278) :=
  labelled_rule g278 g279 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3]).get
    4 1 (by exact @boundg279) (by exact @boundg2) (by decide) (by decide)

def g278p2 : Rule (edge g278) :=
  labelled_rule g278 g277 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg277) (by exact @boundg10) (by decide) (by decide)

theorem boundg278 : Universal (edge g278) 7 :=
  ScoreSeed.by_scores ([g278p0, g278p1, g278p2] : List (Rule (edge g278))).get 7 3 4 (by decide) middle66

def g273p5 : Rule (edge g273) :=
  labelled_rule g273 g10 g278 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 7 (by exact @boundg10) (by exact @boundg278) (by decide) (by decide)

theorem boundg273 : Universal (edge g273) 8 :=
  ScoreSeed.by_scores ([g273p0, g273p1, g273p2, g273p5] : List (Rule (edge g273))).get 8 3 4 (by decide) middle64

def g269p2 : Rule (edge g269) :=
  labelled_rule g269 g10 g273 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg10) (by exact @boundg273) (by decide) (by decide)

def g280 : Edges 7 := [(0,1), (0,3), (2,1), (3,4), (5,0), (6,1)]

noncomputable def middle67grade : Fin 7 → ℕ := ([0, 0, 0, 4, 0, 0, 0]).get

theorem middle67 : PortOrder.Middle (edge g280) 9 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g280) middle67grade 9 3 4 {3}
    [(0,3,false,0), (1,0,true,0), (2,1,false,0), (6,1,false,0), (4,3,true,0), (5,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g280) (edge g2) middle67grade {3} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g281 : Edges 5 := [(1,0), (2,3), (4,0)]

theorem boundg281 : Universal (edge g281) 5 :=
  combine_pieces g281 g13 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2]).get
    4 2 (by exact @boundg13) (by exact @boundg9) (by decide) (by decide)

def g280p0 : Rule (edge g280) :=
  labelled_rule g280 g2 g281 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg281) (by decide) (by decide)

def g280p1 : Rule (edge g280) :=
  labelled_rule g280 g272 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg272) (by exact @boundg10) (by decide) (by decide)

def g280p2 : Rule (edge g280) :=
  labelled_rule g280 g10 g275 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg10) (by exact @boundg275) (by decide) (by decide)

theorem boundg280 : Universal (edge g280) 9 :=
  ScoreSeed.by_scores ([g280p0, g280p1, g280p2] : List (Rule (edge g280))).get 9 3 4 (by decide) middle67

def g269p3 : Rule (edge g269) :=
  labelled_rule g269 g280 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg280) (by exact @boundg10) (by decide) (by decide)

theorem boundg269 : Universal (edge g269) 10 :=
  ScoreSeed.by_scores ([g269p0, g269p1, g269p2, g269p3] : List (Rule (edge g269))).get 10 4 5 (by decide) middle63

def g265p3 : Rule (edge g265) :=
  labelled_rule g265 g10 g269 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg10) (by exact @boundg269) (by decide) (by decide)

def g282 : Edges 8 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0), (7,1)]

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
