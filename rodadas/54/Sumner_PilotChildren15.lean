import Sumner_PilotChildren14

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g542p1 : Rule (edge g542) :=
  labelled_rule g542 g46 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @boundg46) (by exact @boundg10) (by decide) (by decide)

theorem boundg542 : Universal (edge g542) 13 :=
  ScoreSeed.by_scores ([g542p2, g542p3, g542p1] : List (Rule (edge g542))).get 13 6 7 (by decide) middle141

def g539p7 : Rule (edge g539) :=
  labelled_rule g539 g10 g542 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg10) (by exact @boundg542) (by decide) (by decide)

theorem boundg539 : Universal (edge g539) 14 :=
  ScoreSeed.by_scores ([g539p2, g539p3, g539p1, g539p7] : List (Rule (edge g539))).get 14 6 7 (by decide) middle140

def g536p2 : Rule (edge g536) :=
  labelled_rule g536 g539 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg539) (by exact @boundg10) (by decide) (by decide)

def g544 : Edges 10 := [(0,1), (0,3), (1,2), (3,8), (4,3), (4,5), (4,6), (4,7), (9,0)]

def g545 : Edges 10 := [(0,9), (1,0), (2,1), (3,0), (3,4), (5,4), (6,4), (7,4), (8,3)]

noncomputable def middle142grade : Fin 10 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle142 : PortOrder.Middle (edge g545) 14 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g545) middle142grade 14 5 7 {0}
    [(1,0,false,0), (3,0,false,0), (4,3,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (2,1,false,0), (8,3,false,0), (9,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g545) (edge g2) middle142grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g546 : Edges 8 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,0)]

theorem boundg546 : Universal (edge g546) 8 :=
  combine_pieces g546 g49 g11 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3]).get
    6 4 (by exact @boundg49) (by exact @boundg11) (by decide) (by decide)

def g544p3 : Rule (edge g544) :=
  labelled_rule g544 g546 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7]).get
    8 1 (by exact @boundg546) (by exact @boundg2) (by decide) (by decide)

def g544p4 : Rule (edge g544) :=
  labelled_rule g544 g10 g538 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg10) (by exact @boundg538) (by decide) (by decide)

def g544p2 : Rule (edge g544) :=
  labelled_rule g544 g542 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 0 (by exact @boundg542) (by exact @boundg10) (by decide) (by decide)

theorem boundg544 : Universal (edge g544) 14 :=
  ScoreSeed.by_scores ([g544p3, g544p4, g544p2] : List (Rule (edge g544))).get 14 6 8 (by decide) (PortOrder.turn_middle (D:=edge g544) (E:=edge g545) (by decide) middle142 (by decide))

def g536p8 : Rule (edge g536) :=
  labelled_rule g536 g10 g544 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg10) (by exact @boundg544) (by decide) (by decide)

theorem boundg536 : Universal (edge g536) 15 :=
  ScoreSeed.by_scores ([g536p3, g536p4, g536p2, g536p8] : List (Rule (edge g536))).get 15 6 8 (by decide) middle139

theorem boundg535 : Universal (edge g535) 15 :=
  combine_pieces g535 g536 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 3 (by exact @boundg536) (by exact @boundg7) (by decide) (by decide)

def g534p2 : Rule (edge g534) :=
  labelled_rule g534 g2 g535 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
    1 15 (by exact @boundg2) (by exact @boundg535) (by decide) (by decide)

def g547 : Edges 14 := [(0,5), (1,2), (1,3), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,1)]

theorem boundg547 : Universal (edge g547) 16 :=
  combine_pieces g547 g43 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 4]).get
    12 7 (by exact @boundg43) (by exact @boundg4) (by decide) (by decide)

def g534p1 : Rule (edge g534) :=
  labelled_rule g534 g547 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg547) (by exact @boundg2) (by decide) (by decide)

def g548 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (14,2)]

noncomputable def middle143grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle143 : PortOrder.Middle (edge g548) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g548) middle143grade 24 10 13 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (0,6,false,0), (12,6,true,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (13,0,false,0), (5,1,true,0), (14,2,false,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g548) (edge g2) middle143grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g549 : Edges 13 := [(0,4), (1,2), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,1)]

theorem boundg549 : Universal (edge g549) 14 :=
  combine_pieces g549 g43 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 3]).get
    12 5 (by exact @boundg43) (by exact @boundg18) (by decide) (by decide)

def g548p1 : Rule (edge g548) :=
  labelled_rule g548 g549 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 1 (by exact @boundg549) (by exact @boundg2) (by decide) (by decide)

def g550 : Edges 13 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,10), (11,0), (12,2)]

theorem boundg550 : Universal (edge g550) 14 :=
  combine_pieces g550 g509 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg509) (by exact @boundg7) (by decide) (by decide)

def g548p7 : Rule (edge g548) :=
  labelled_rule g548 g2 g550 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg2) (by exact @boundg550) (by decide) (by decide)

def g551 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,2)]

noncomputable def middle144grade : Fin 14 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle144 : PortOrder.Middle (edge g551) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g551) middle144grade 21 9 11 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (12,0,false,0), (3,2,true,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (13,2,false,0), (11,5,true,0), (4,1,true,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g551) (edge g2) middle144grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g552 : Edges 12 := [(0,3), (1,0), (1,2), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,1)]

theorem boundg552 : Universal (edge g552) 12 :=
  combine_pieces g552 g93 g505 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    11 5 (by exact @boundg93) (by exact @boundg505) (by decide) (by decide)

def g551p0 : Rule (edge g551) :=
  labelled_rule g551 g2 g552 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg2) (by exact @boundg552) (by decide) (by decide)

def g553 : Edges 12 := [(0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0), (11,1)]

theorem boundg553 : Universal (edge g553) 12 :=
  combine_pieces g553 g43 g30 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 2]).get
    12 3 (by exact @boundg43) (by exact @boundg30) (by decide) (by decide)

def g551p1 : Rule (edge g551) :=
  labelled_rule g551 g553 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 1 (by exact @boundg553) (by exact @boundg2) (by decide) (by decide)

def g554 : Edges 13 := [(0,1), (0,4), (1,3), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,2)]

noncomputable def middle145grade : Fin 13 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle145 : PortOrder.Middle (edge g554) 19 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g554) middle145grade 19 7 10 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (5,4,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (12,2,false,0), (10,4,true,0), (11,0,false,0), (3,1,true,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g554) (edge g2) middle145grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g555 : Edges 11 := [(0,2), (1,0), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,1)]

theorem boundg555 : Universal (edge g555) 11 :=
  combine_pieces g555 g93 g517 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 3]).get
    11 4 (by exact @boundg93) (by exact @boundg517) (by decide) (by decide)

def g554p0 : Rule (edge g554) :=
  labelled_rule g554 g2 g555 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg555) (by decide) (by decide)

def g556 : Edges 11 := [(0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0), (10,1)]

theorem boundg556 : Universal (edge g556) 12 :=
  combine_pieces g556 g43 g14 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1]).get
    12 2 (by exact @boundg43) (by exact @boundg14) (by decide) (by decide)

def g554p1 : Rule (edge g554) :=
  labelled_rule g554 g556 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg556) (by exact @boundg2) (by decide) (by decide)

def g557 : Edges 12 := [(0,1), (0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0), (11,2)]

noncomputable def middle146grade : Fin 12 → ℕ := ([0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle146 : PortOrder.Middle (edge g557) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g557) middle146grade 17 7 9 {3}
    [(0,3,false,0), (4,3,false,0), (1,0,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (2,1,false,0), (11,2,false,0), (10,0,false,0), (9,3,true,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g557) (edge g2) middle146grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g558 : Edges 10 := [(0,1), (2,1), (3,4), (3,5), (3,6), (7,3), (8,0), (9,2)]

theorem boundg558 : Universal (edge g558) 10 :=
  combine_pieces g558 g4 g521 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 5 (by exact @boundg4) (by exact @boundg521) (by decide) (by decide)

def g557p3 : Rule (edge g557) :=
  labelled_rule g557 g558 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    10 1 (by exact @boundg558) (by exact @boundg2) (by decide) (by decide)

def g559 : Edges 10 := [(0,1), (0,3), (2,1), (3,7), (8,0), (9,2)]

theorem boundg559 : Universal (edge g559) 10 :=
  combine_pieces g559 g519 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg519) (by exact @boundg7) (by decide) (by decide)

def g557p4 : Rule (edge g557) :=
  labelled_rule g557 g2 g559 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg559) (by decide) (by decide)

def g557p1 : Rule (edge g557) :=
  labelled_rule g557 g556 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg556) (by exact @boundg10) (by decide) (by decide)

def g560 : Edges 11 := [(0,1), (0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,2)]

noncomputable def middle147grade : Fin 11 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle147 : PortOrder.Middle (edge g560) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g560) middle147grade 16 7 8 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,false,0), (10,2,false,0), (9,3,true,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g560) (edge g2) middle147grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g561 : Edges 9 := [(0,1), (2,1), (3,4), (3,5), (3,6), (7,3), (8,2)]

def g562 : Edges 4 := [(0,1), (2,1), (3,2)]

def g562p0 : Rule (edge g562) :=
  labelled_rule g562 g10 g122 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    0 3 (by exact @boundg10) (by exact @boundg122) (by decide) (by decide)

def g562p2 : Rule (edge g562) :=
  labelled_rule g562 g2 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0]).get
    1 2 (by exact @boundg2) (by exact @boundg9) (by decide) (by decide)

theorem boundg562 : Universal (edge g562) 4 :=
  by_window ([g562p0, g562p2] : List (Rule (edge g562))).get 4 0 2 (by decide) (by decide)

theorem boundg561 : Universal (edge g561) 9 :=
  combine_pieces g561 g4 g562 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    7 4 (by exact @boundg4) (by exact @boundg562) (by decide) (by decide)

def g560p3 : Rule (edge g560) :=
  labelled_rule g560 g561 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8]).get
    9 1 (by exact @boundg561) (by exact @boundg2) (by decide) (by decide)

def g563 : Edges 9 := [(0,1), (0,3), (2,1), (3,7), (8,2)]

theorem boundg563 : Universal (edge g563) 9 :=
  combine_pieces g563 g522 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5]).get
    8 3 (by exact @boundg522) (by exact @boundg7) (by decide) (by decide)

def g560p4 : Rule (edge g560) :=
  labelled_rule g560 g2 g563 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg2) (by exact @boundg563) (by decide) (by decide)

def g564 : Edges 10 := [(1,0), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,1)]

theorem boundg564 : Universal (edge g564) 11 :=
  combine_pieces g564 g93 g122 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 2]).get
    11 3 (by exact @boundg93) (by exact @boundg122) (by decide) (by decide)

def g560p0 : Rule (edge g560) :=
  labelled_rule g560 g10 g564 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg10) (by exact @boundg564) (by decide) (by decide)

def g565 : Edges 10 := [(0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,1)]

def g566 : Edges 8 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2)]

noncomputable def middle148grade : Fin 8 → ℕ := ([0, 0, 5, 0, 0, 0, 0, 0]).get

theorem middle148 : PortOrder.Middle (edge g566) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g566) middle148grade 11 4 5 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (7,1,true,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g566) (edge g2) middle148grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g567 : Edges 6 := [(0,1), (1,5)]

theorem boundg567 : Universal (edge g567) 6 :=
  combine_pieces g567 g181 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2]).get
    3 3 (by exact @boundg181) (by exact @boundg7) (by decide) (by decide)

def g566p2 : Rule (edge g566) :=
  labelled_rule g566 g2 g567 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg567) (by decide) (by decide)

def g568 : Edges 6 := [(1,2), (1,3), (1,4), (5,1)]

theorem boundg568 : Universal (edge g568) 7 :=
  combine_pieces g568 g4 g2 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 1 (by exact @boundg4) (by exact @boundg2) (by decide) (by decide)

def g566p1 : Rule (edge g566) :=
  labelled_rule g566 g568 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0)]).get
    7 1 (by exact @boundg568) (by exact @boundg2) (by decide) (by decide)

def g569 : Edges 7 := [(0,1), (1,6), (2,1), (2,3), (2,4), (5,2)]

noncomputable def middle149grade : Fin 7 → ℕ := ([0, 0, 4, 0, 0, 0, 0]).get

theorem middle149 : PortOrder.Middle (edge g569) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g569) middle149grade 9 4 4 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (5,2,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g569) (edge g2) middle149grade {2} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g570 : Edges 5 := [(1,2), (1,3), (4,1)]

theorem boundg570 : Universal (edge g570) 5 :=
  combine_pieces g570 g18 g2 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 1 (by exact @boundg18) (by exact @boundg2) (by decide) (by decide)

def g569p1 : Rule (edge g569) :=
  labelled_rule g569 g570 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0)]).get
    5 1 (by exact @boundg570) (by exact @boundg2) (by decide) (by decide)

def g571 : Edges 5 := [(0,1), (1,4)]

theorem boundg571 : Universal (edge g571) 5 :=
  combine_pieces g571 g181 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2]).get
    3 2 (by exact @boundg181) (by exact @boundg8) (by decide) (by decide)

def g569p2 : Rule (edge g569) :=
  labelled_rule g569 g2 g571 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg571) (by decide) (by decide)

def g569p0 : Rule (edge g569) :=
  labelled_rule g569 g10 g79 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg10) (by exact @boundg79) (by decide) (by decide)

def g572 : Edges 6 := [(0,1), (1,5), (2,1), (2,3), (4,2)]

noncomputable def middle150grade : Fin 6 → ℕ := ([0, 3, 0, 0, 0, 0]).get

theorem middle150 : PortOrder.Middle (edge g572) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g572) middle150grade 7 3 3 {1}
    [(0,1,false,0), (2,1,false,0), (3,2,true,0), (5,1,true,0), (4,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g572) (edge g2) middle150grade {1} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g572p0 : Rule (edge g572) :=
  labelled_rule g572 g10 g20 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg20) (by decide) (by decide)

def g573 : Edges 4 := [(1,2), (3,1)]

theorem boundg573 : Universal (edge g573) 4 :=
  combine_pieces g573 g2 g30 ([.inl 0, .inr 0, .inr 1, .inr 2]).get
    1 3 (by exact @boundg2) (by exact @boundg30) (by decide) (by decide)

def g572p1 : Rule (edge g572) :=
  labelled_rule g572 g573 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0)]).get
    4 1 (by exact @boundg573) (by exact @boundg2) (by decide) (by decide)

def g574 : Edges 4 := [(0,1), (1,3)]

theorem boundg574 : Universal (edge g574) 4 :=
  combine_pieces g574 g181 g2 ([.inl 0, .inl 1, .inr 0, .inl 2]).get
    3 1 (by exact @boundg181) (by exact @boundg2) (by decide) (by decide)

def g572p2 : Rule (edge g572) :=
  labelled_rule g572 g2 g574 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg574) (by decide) (by decide)

def g575 : Edges 5 := [(0,1), (1,4), (2,1), (3,2)]

theorem boundg575 : Universal (edge g575) 5 :=
  PortSmall.certified g575 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 4, 3, 2]).get, ([0, 1, 3, 2, 4]).get, ([2, 3, 1, 0, 4]).get] (by decide) (by decide) (by decide)

def g572p3 : Rule (edge g572) :=
  labelled_rule g572 g575 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    5 0 (by exact @boundg575) (by exact @boundg10) (by decide) (by decide)

theorem boundg572 : Universal (edge g572) 7 :=
  ScoreSeed.by_scores ([g572p0, g572p1, g572p2, g572p3] : List (Rule (edge g572))).get 7 3 3 (by decide) middle150

def g569p3 : Rule (edge g569) :=
  labelled_rule g569 g572 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg572) (by exact @boundg10) (by decide) (by decide)

theorem boundg569 : Universal (edge g569) 9 :=
  ScoreSeed.by_scores ([g569p1, g569p2, g569p0, g569p3] : List (Rule (edge g569))).get 9 4 4 (by decide) middle149

def g566p3 : Rule (edge g566) :=
  labelled_rule g566 g569 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg569) (by exact @boundg10) (by decide) (by decide)

def g576 : Edges 7 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5)]

noncomputable def middle151grade : Fin 7 → ℕ := ([0, 0, 5, 0, 0, 0, 0]).get

theorem middle151 : PortOrder.Middle (edge g576) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g576) middle151grade 10 4 5 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (5,2,true,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g576) (edge g2) middle151grade {2} ([0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g576p2 : Rule (edge g576) :=
  labelled_rule g576 g10 g567 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg10) (by exact @boundg567) (by decide) (by decide)

def g577 : Edges 5 := [(1,2), (1,3), (1,4)]

theorem boundg577 : Universal (edge g577) 6 :=
  combine_pieces g577 g49 g2 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 1 (by exact @boundg49) (by exact @boundg2) (by decide) (by decide)

def g576p1 : Rule (edge g576) :=
  labelled_rule g576 g577 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0)]).get
    6 1 (by exact @boundg577) (by exact @boundg2) (by decide) (by decide)

def g578 : Edges 6 := [(0,1), (1,5), (2,1), (2,3), (2,4)]

def g579 : Edges 4 := [(1,2), (1,3)]

theorem boundg579 : Universal (edge g579) 4 :=
  combine_pieces g579 g42 g2 ([.inr 0, .inl 0, .inl 1, .inl 2]).get
    4 1 (by exact @boundg42) (by exact @boundg2) (by decide) (by decide)

def g578p1 : Rule (edge g578) :=
  labelled_rule g578 g579 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0)]).get
    4 1 (by exact @boundg579) (by exact @boundg2) (by decide) (by decide)

def g580 : Edges 5 := [(0,1), (1,4), (2,1), (2,3)]

theorem boundg580 : Universal (edge g580) 5 :=
  PortSmall.certified g580 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 3, 4, 2]).get, ([0, 3, 1, 2, 4]).get, ([1, 3, 2, 0, 4]).get, ([0, 2, 1, 3, 4]).get, ([4, 2, 0, 1, 3]).get] (by decide) (by decide) (by decide)

def g578p3 : Rule (edge g578) :=
  labelled_rule g578 g580 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    5 0 (by exact @boundg580) (by exact @boundg10) (by decide) (by decide)

theorem boundg578 : Universal (edge g578) 8 :=
  by_window ([g578p1, g578p3] : List (Rule (edge g578))).get 8 4 0 (by decide) (by decide)

def g576p3 : Rule (edge g576) :=
  labelled_rule g576 g578 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg578) (by exact @boundg10) (by decide) (by decide)

theorem boundg576 : Universal (edge g576) 10 :=
  ScoreSeed.by_scores ([g576p2, g576p1, g576p3] : List (Rule (edge g576))).get 10 4 5 (by decide) middle151

def g566p6 : Rule (edge g566) :=
  labelled_rule g566 g10 g576 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 10 (by exact @boundg10) (by exact @boundg576) (by decide) (by decide)

theorem boundg566 : Universal (edge g566) 11 :=
  ScoreSeed.by_scores ([g566p2, g566p1, g566p3, g566p6] : List (Rule (edge g566))).get 11 4 5 (by decide) middle148

theorem boundg565 : Universal (edge g565) 11 :=
  combine_pieces g565 g566 g14 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 1]).get
    11 2 (by exact @boundg566) (by exact @boundg14) (by decide) (by decide)

def g560p1 : Rule (edge g560) :=
  labelled_rule g560 g565 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg565) (by exact @boundg10) (by decide) (by decide)

theorem boundg560 : Universal (edge g560) 16 :=
  ScoreSeed.by_scores ([g560p3, g560p4, g560p0, g560p1] : List (Rule (edge g560))).get 16 7 8 (by decide) middle147

def g557p10 : Rule (edge g557) :=
  labelled_rule g557 g10 g560 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10)]).get
    0 16 (by exact @boundg10) (by exact @boundg560) (by decide) (by decide)

theorem boundg557 : Universal (edge g557) 17 :=
  ScoreSeed.by_scores ([g557p3, g557p4, g557p1, g557p10] : List (Rule (edge g557))).get 17 7 9 (by decide) middle146

def g554p3 : Rule (edge g554) :=
  labelled_rule g554 g557 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg557) (by exact @boundg10) (by decide) (by decide)

def g581 : Edges 12 := [(0,1), (0,4), (1,3), (2,1), (4,9), (5,4), (5,6), (5,7), (5,8), (10,0), (11,2)]

noncomputable def middle152grade : Fin 12 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle152 : PortOrder.Middle (edge g581) 18 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g581) middle152grade 18 7 9 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (5,4,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (11,2,false,0), (9,4,true,0), (10,0,false,0), (3,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g581) (edge g2) middle152grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g582 : Edges 10 := [(0,2), (1,0), (3,8), (4,3), (4,5), (4,6), (4,7), (9,1)]

def g583 : Edges 6 := [(0,5), (1,0), (1,2), (1,3), (1,4)]

def g583p1 : Rule (edge g583) :=
  labelled_rule g583 g10 g94 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg94) (by decide) (by decide)

theorem boundg583 : Universal (edge g583) 10 :=
  by_window ([g583p1] : List (Rule (edge g583))).get 10 0 5 (by decide) (by decide)

theorem boundg582 : Universal (edge g582) 10 :=
  combine_pieces g582 g583 g517 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 3]).get
    10 4 (by exact @boundg583) (by exact @boundg517) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
