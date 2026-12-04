import Sumner_PilotChildren15

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g581p0 : Rule (edge g581) :=
  labelled_rule g581 g2 g582 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg582) (by decide) (by decide)

def g584 : Edges 10 := [(0,2), (2,7), (3,2), (3,4), (3,5), (3,6), (8,0), (9,1)]

theorem boundg584 : Universal (edge g584) 11 :=
  combine_pieces g584 g46 g14 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 1]).get
    11 2 (by exact @boundg46) (by exact @boundg14) (by decide) (by decide)

def g581p1 : Rule (edge g581) :=
  labelled_rule g581 g584 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 1 (by exact @boundg584) (by exact @boundg2) (by decide) (by decide)

def g585 : Edges 11 := [(0,1), (0,3), (2,1), (3,8), (4,3), (4,5), (4,6), (4,7), (9,0), (10,2)]

noncomputable def middle153grade : Fin 11 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle153 : PortOrder.Middle (edge g585) 17 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g585) middle153grade 17 8 9 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,false,0), (10,2,false,0), (9,0,false,0), (8,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g585) (edge g2) middle153grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g586 : Edges 9 := [(0,1), (2,1), (3,4), (3,5), (3,6), (7,0), (8,2)]

theorem boundg586 : Universal (edge g586) 9 :=
  combine_pieces g586 g49 g521 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4]).get
    6 5 (by exact @boundg49) (by exact @boundg521) (by decide) (by decide)

def g585p3 : Rule (edge g585) :=
  labelled_rule g585 g586 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    9 1 (by exact @boundg586) (by exact @boundg2) (by decide) (by decide)

def g585p4 : Rule (edge g585) :=
  labelled_rule g585 g10 g559 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg10) (by exact @boundg559) (by decide) (by decide)

def g585p1 : Rule (edge g585) :=
  labelled_rule g585 g584 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg584) (by exact @boundg10) (by decide) (by decide)

theorem boundg585 : Universal (edge g585) 17 :=
  ScoreSeed.by_scores ([g585p3, g585p4, g585p1] : List (Rule (edge g585))).get 17 8 9 (by decide) middle153

def g581p3 : Rule (edge g581) :=
  labelled_rule g581 g585 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 0 (by exact @boundg585) (by exact @boundg10) (by decide) (by decide)

def g587 : Edges 11 := [(0,1), (0,4), (1,3), (2,1), (4,8), (9,0), (10,2)]

theorem boundg587 : Universal (edge g587) 11 :=
  combine_pieces g587 g515 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg515) (by exact @boundg7) (by decide) (by decide)

def g581p5 : Rule (edge g581) :=
  labelled_rule g581 g10 g587 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg10) (by exact @boundg587) (by decide) (by decide)

theorem boundg581 : Universal (edge g581) 18 :=
  ScoreSeed.by_scores ([g581p0, g581p1, g581p3, g581p5] : List (Rule (edge g581))).get 18 7 9 (by decide) middle152

def g554p9 : Rule (edge g554) :=
  labelled_rule g554 g10 g581 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg10) (by exact @boundg581) (by decide) (by decide)

theorem boundg554 : Universal (edge g554) 19 :=
  ScoreSeed.by_scores ([g554p0, g554p1, g554p3, g554p9] : List (Rule (edge g554))).get 19 7 10 (by decide) middle145

def g551p3 : Rule (edge g551) :=
  labelled_rule g551 g554 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg554) (by exact @boundg10) (by decide) (by decide)

def g588 : Edges 13 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,10), (6,5), (6,7), (6,8), (6,9), (11,0), (12,2)]

noncomputable def middle154grade : Fin 13 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle154 : PortOrder.Middle (edge g588) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g588) middle154grade 20 9 10 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (11,0,false,0), (3,2,true,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (12,2,false,0), (10,5,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g588) (edge g2) middle154grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g589 : Edges 11 := [(0,3), (1,0), (1,2), (4,9), (5,4), (5,6), (5,7), (5,8), (10,1)]

theorem boundg589 : Universal (edge g589) 11 :=
  combine_pieces g589 g583 g505 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 4]).get
    10 5 (by exact @boundg583) (by exact @boundg505) (by decide) (by decide)

def g588p0 : Rule (edge g588) :=
  labelled_rule g588 g2 g589 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg589) (by decide) (by decide)

def g590 : Edges 11 := [(0,3), (1,2), (3,8), (4,3), (4,5), (4,6), (4,7), (9,0), (10,1)]

theorem boundg590 : Universal (edge g590) 11 :=
  combine_pieces g590 g46 g30 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 2]).get
    11 3 (by exact @boundg46) (by exact @boundg30) (by decide) (by decide)

def g588p1 : Rule (edge g588) :=
  labelled_rule g588 g590 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 1 (by exact @boundg590) (by exact @boundg2) (by decide) (by decide)

def g588p3 : Rule (edge g588) :=
  labelled_rule g588 g581 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg581) (by exact @boundg10) (by decide) (by decide)

def g591 : Edges 12 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,9), (10,0), (11,2)]

theorem boundg591 : Universal (edge g591) 12 :=
  combine_pieces g591 g512 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg512) (by exact @boundg7) (by decide) (by decide)

def g588p6 : Rule (edge g588) :=
  labelled_rule g588 g10 g591 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg10) (by exact @boundg591) (by decide) (by decide)

theorem boundg588 : Universal (edge g588) 20 :=
  ScoreSeed.by_scores ([g588p0, g588p1, g588p3, g588p6] : List (Rule (edge g588))).get 20 9 10 (by decide) middle154

def g551p10 : Rule (edge g551) :=
  labelled_rule g551 g10 g588 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg10) (by exact @boundg588) (by decide) (by decide)

theorem boundg551 : Universal (edge g551) 21 :=
  ScoreSeed.by_scores ([g551p0, g551p1, g551p3, g551p10] : List (Rule (edge g551))).get 21 9 11 (by decide) middle144

def g548p3 : Rule (edge g548) :=
  labelled_rule g548 g551 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg551) (by exact @boundg10) (by decide) (by decide)

def g592 : Edges 14 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,11), (7,6), (7,8), (7,9), (7,10), (12,0), (13,2)]

noncomputable def middle155grade : Fin 14 → ℕ := ([0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle155 : PortOrder.Middle (edge g592) 23 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g592) middle155grade 23 10 13 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (12,0,false,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (13,2,false,0), (11,6,true,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g592) (edge g2) middle155grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g593 : Edges 12 := [(0,4), (1,2), (1,3), (4,9), (5,4), (5,6), (5,7), (5,8), (10,0), (11,1)]

theorem boundg593 : Universal (edge g593) 13 :=
  combine_pieces g593 g46 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 3]).get
    11 5 (by exact @boundg46) (by exact @boundg18) (by decide) (by decide)

def g592p1 : Rule (edge g592) :=
  labelled_rule g592 g593 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg593) (by exact @boundg2) (by decide) (by decide)

def g592p7 : Rule (edge g592) :=
  labelled_rule g592 g10 g550 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg10) (by exact @boundg550) (by decide) (by decide)

def g592p3 : Rule (edge g592) :=
  labelled_rule g592 g588 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg588) (by exact @boundg10) (by decide) (by decide)

theorem boundg592 : Universal (edge g592) 23 :=
  ScoreSeed.by_scores ([g592p1, g592p7, g592p3] : List (Rule (edge g592))).get 23 10 13 (by decide) middle155

def g548p11 : Rule (edge g548) :=
  labelled_rule g548 g10 g592 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 23 (by exact @boundg10) (by exact @boundg592) (by decide) (by decide)

theorem boundg548 : Universal (edge g548) 24 :=
  ScoreSeed.by_scores ([g548p1, g548p7, g548p3, g548p11] : List (Rule (edge g548))).get 24 10 13 (by decide) middle143

def g534p3 : Rule (edge g534) :=
  labelled_rule g534 g548 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg548) (by exact @boundg10) (by decide) (by decide)

def g594 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,12), (8,7), (8,9), (8,10), (8,11), (13,0), (14,2)]

noncomputable def middle156grade : Fin 15 → ℕ := ([0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle156 : PortOrder.Middle (edge g594) 25 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g594) middle156grade 25 10 13 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (6,1,true,0), (12,7,true,0), (13,0,false,0), (14,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g594) (edge g2) middle156grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g595 : Edges 13 := [(0,1), (0,6), (1,5), (6,11), (7,6), (7,8), (7,9), (7,10), (12,0)]

theorem boundg595 : Universal (edge g595) 14 :=
  combine_pieces g595 g544 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg544) (by exact @boundg7) (by decide) (by decide)

def g594p2 : Rule (edge g594) :=
  labelled_rule g594 g2 g595 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0]).get
    1 14 (by exact @boundg2) (by exact @boundg595) (by decide) (by decide)

def g596 : Edges 13 := [(0,5), (1,2), (1,3), (1,4), (5,10), (6,5), (6,7), (6,8), (6,9), (11,0), (12,1)]

theorem boundg596 : Universal (edge g596) 15 :=
  combine_pieces g596 g46 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 4]).get
    11 7 (by exact @boundg46) (by exact @boundg4) (by decide) (by decide)

def g594p1 : Rule (edge g594) :=
  labelled_rule g594 g596 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg596) (by exact @boundg2) (by decide) (by decide)

def g594p3 : Rule (edge g594) :=
  labelled_rule g594 g592 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 0 (by exact @boundg592) (by exact @boundg10) (by decide) (by decide)

def g597 : Edges 14 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,11), (12,0), (13,2)]

theorem boundg597 : Universal (edge g597) 15 :=
  combine_pieces g597 g507 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10]).get
    15 3 (by exact @boundg507) (by exact @boundg7) (by decide) (by decide)

def g594p8 : Rule (edge g594) :=
  labelled_rule g594 g10 g597 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg10) (by exact @boundg597) (by decide) (by decide)

theorem boundg594 : Universal (edge g594) 25 :=
  ScoreSeed.by_scores ([g594p2, g594p1, g594p3, g594p8] : List (Rule (edge g594))).get 25 10 13 (by decide) middle156

def g534p12 : Rule (edge g534) :=
  labelled_rule g534 g10 g594 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 25 (by exact @boundg10) (by exact @boundg594) (by decide) (by decide)

theorem boundg534 : Universal (edge g534) 26 :=
  ScoreSeed.by_scores ([g534p2, g534p1, g534p3, g534p12] : List (Rule (edge g534))).get 26 10 14 (by decide) middle138

def g475p6 : Rule (edge g475) :=
  labelled_rule g475 g10 g534 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 26 (by exact @boundg10) (by exact @boundg534) (by decide) (by decide)

noncomputable def a6roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 8 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g475) :=
  PortOrder.labelled g475 (PortOrder.four 1 8 5 1) (PortOrder.four 1 13 7 1) (PortOrder.four 14 13 15 15)
    (PortOrder.forests g2 g482 g4 g2) (PortOrder.four_bounds g2 g482 g4 g2 (by exact @boundg2) (by exact @boundg482) (by exact @boundg4) (by exact @boundg2))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g475.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g482 g4 g2) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case2In : Universal (edge g475) 32 :=
  PortOrder.by_crossing ([g475p9, g475p6] : List (Rule (edge g475))).get ([a6] : List (PortOrder.Rule (edge g475))).get 32 16 (by decide) (by decide) (by decide)

def g598 : Edges 17 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,16), (6,2), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9), (15,0)]

def g599 : Edges 15 := [(0,1), (0,6), (1,5), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

def g600 : Edges 4 := []

theorem boundg600 : Universal (edge g600) 4 :=
  linear g600 ([0, 1, 2, 3]).get (by decide) (by decide)

theorem boundg599 : Universal (edge g599) 15 :=
  combine_pieces g599 g536 g600 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 3]).get
    15 4 (by exact @boundg536) (by exact @boundg600) (by decide) (by decide)

def g598p2 : Rule (edge g598) :=
  labelled_rule g598 g2 g599 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 15 (by exact @boundg2) (by exact @boundg599) (by decide) (by decide)

def g601 : Edges 16 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (2,15), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0)]

noncomputable def middle157grade : Fin 16 → ℕ := ([0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle157 : PortOrder.Middle (edge g601) 27 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g601) middle157grade 27 11 14 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (15,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (6,1,true,0), (13,7,true,0), (14,0,false,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g601) (edge g2) middle157grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g601p2 : Rule (edge g601) :=
  labelled_rule g601 g10 g599 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 15 (by exact @boundg10) (by exact @boundg599) (by decide) (by decide)

def g602 : Edges 14 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5), (2,13), (7,8), (7,9), (7,10), (11,7), (12,0)]

def g603 : Edges 9 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5), (2,8), (7,0)]

noncomputable def middle158grade : Fin 9 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle158 : PortOrder.Middle (edge g603) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g603) middle158grade 14 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,2,true,0), (0,1,false,0), (7,0,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g603) (edge g2) middle158grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g604 : Edges 8 := [(0,1), (1,5), (6,0)]

theorem boundg604 : Universal (edge g604) 8 :=
  combine_pieces g604 g11 g600 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inr 3]).get
    4 4 (by exact @boundg11) (by exact @boundg600) (by decide) (by decide)

def g603p2 : Rule (edge g603) :=
  labelled_rule g603 g10 g604 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg604) (by decide) (by decide)

def g605 : Edges 7 := [(1,2), (1,3), (1,4), (1,6), (5,0)]

def g606 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

def g606p0 : Rule (edge g606) :=
  labelled_rule g606 g10 g600 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg10) (by exact @boundg600) (by decide) (by decide)

theorem boundg606 : Universal (edge g606) 8 :=
  by_window ([g606p0] : List (Rule (edge g606))).get 8 0 4 (by decide) (by decide)

theorem boundg605 : Universal (edge g605) 8 :=
  combine_pieces g605 g606 g14 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inl 4]).get
    8 2 (by exact @boundg606) (by exact @boundg14) (by decide) (by decide)

def g603p1 : Rule (edge g603) :=
  labelled_rule g603 g605 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    8 1 (by exact @boundg605) (by exact @boundg2) (by decide) (by decide)

def g607 : Edges 8 := [(0,1), (1,5), (2,1), (2,3), (2,4), (2,7), (6,0)]

def g608 : Edges 8 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,1), (7,2)]

noncomputable def middle159grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle159 : PortOrder.Middle (edge g608) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g608) middle159grade 11 4 5 {0}
    [(1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (7,2,false,0), (6,0,true,0), (5,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g608) (edge g2) middle159grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g609 : Edges 6 := [(1,2), (1,3), (1,5), (4,0)]

theorem boundg609 : Universal (edge g609) 6 :=
  combine_pieces g609 g49 g14 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inl 3]).get
    6 2 (by exact @boundg49) (by exact @boundg14) (by decide) (by decide)

def g607p1 : Rule (edge g607) :=
  labelled_rule g607 g609 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5]).get
    6 1 (by exact @boundg609) (by exact @boundg2) (by decide) (by decide)

def g610 : Edges 7 := [(0,1), (1,4), (5,0)]

theorem boundg610 : Universal (edge g610) 7 :=
  combine_pieces g610 g11 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inr 2]).get
    4 3 (by exact @boundg11) (by exact @boundg7) (by decide) (by decide)

def g607p2 : Rule (edge g607) :=
  labelled_rule g607 g10 g610 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg10) (by exact @boundg610) (by decide) (by decide)

def g611 : Edges 7 := [(0,1), (1,4), (2,1), (2,3), (2,6), (5,0)]

def g612 : Edges 7 := [(0,5), (1,0), (1,2), (3,2), (4,1), (6,2)]

noncomputable def middle160grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle160 : PortOrder.Middle (edge g612) 9 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g612) middle160grade 9 3 4 {0}
    [(1,0,false,0), (2,1,true,0), (3,2,false,0), (6,2,false,0), (5,0,true,0), (4,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g612) (edge g2) middle160grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g613 : Edges 5 := [(1,2), (1,4), (3,0)]

theorem boundg613 : Universal (edge g613) 5 :=
  combine_pieces g613 g42 g14 ([.inr 0, .inl 0, .inl 1, .inr 1, .inl 2]).get
    4 2 (by exact @boundg42) (by exact @boundg14) (by decide) (by decide)

def g611p1 : Rule (edge g611) :=
  labelled_rule g611 g613 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4]).get
    5 1 (by exact @boundg613) (by exact @boundg2) (by decide) (by decide)

def g614 : Edges 6 := [(0,1), (1,3), (4,0)]

theorem boundg614 : Universal (edge g614) 6 :=
  combine_pieces g614 g11 g8 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inr 1]).get
    4 2 (by exact @boundg11) (by exact @boundg8) (by decide) (by decide)

def g611p2 : Rule (edge g611) :=
  labelled_rule g611 g10 g614 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg10) (by exact @boundg614) (by decide) (by decide)

def g615 : Edges 6 := [(0,1), (1,3), (2,1), (2,5), (4,0)]

noncomputable def middle161grade : Fin 6 → ℕ := ([0, 3, 0, 0, 0, 0]).get

theorem middle161 : PortOrder.Middle (edge g615) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g615) middle161grade 7 3 3 {1}
    [(0,1,false,0), (2,1,false,0), (5,2,true,0), (4,0,false,0), (3,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g615) (edge g2) middle161grade {1} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g616 : Edges 4 := [(0,2), (1,0), (1,3)]

def g616p0 : Rule (edge g616) :=
  labelled_rule g616 g9 g2 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inl 1]).get
    2 1 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

def g616p3 : Rule (edge g616) :=
  labelled_rule g616 g23 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ())]).get
    3 0 (by exact @boundg23) (by exact @boundg10) (by decide) (by decide)

theorem boundg616 : Universal (edge g616) 4 :=
  by_window ([g616p0, g616p3] : List (Rule (edge g616))).get 4 2 0 (by decide) (by decide)

def g615p0 : Rule (edge g615) :=
  labelled_rule g615 g2 g616 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg616) (by decide) (by decide)

def g617 : Edges 4 := [(1,3), (2,0)]

theorem boundg617 : Universal (edge g617) 4 :=
  combine_pieces g617 g14 g9 ([.inl 0, .inr 0, .inl 1, .inr 1]).get
    2 2 (by exact @boundg14) (by exact @boundg9) (by decide) (by decide)

def g615p1 : Rule (edge g615) :=
  labelled_rule g615 g617 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3]).get
    4 1 (by exact @boundg617) (by exact @boundg2) (by decide) (by decide)

def g615p2 : Rule (edge g615) :=
  labelled_rule g615 g10 g261 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg261) (by decide) (by decide)

def g618 : Edges 5 := [(0,1), (2,1), (2,4), (3,0)]

theorem boundg618 : Universal (edge g618) 5 :=
  PortSmall.certified g618 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([3, 4, 0, 2, 1]).get, ([0, 1, 3, 2, 4]).get, ([0, 2, 1, 4, 3]).get, ([0, 3, 1, 4, 2]).get, ([1, 2, 4, 3, 0]).get, ([2, 0, 3, 1, 4]).get, ([2, 4, 3, 0, 1]).get] (by decide) (by decide) (by decide)

def g615p3 : Rule (edge g615) :=
  labelled_rule g615 g618 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    5 0 (by exact @boundg618) (by exact @boundg10) (by decide) (by decide)

theorem boundg615 : Universal (edge g615) 7 :=
  ScoreSeed.by_scores ([g615p0, g615p1, g615p2, g615p3] : List (Rule (edge g615))).get 7 3 3 (by decide) middle161

def g611p3 : Rule (edge g611) :=
  labelled_rule g611 g615 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg615) (by exact @boundg10) (by decide) (by decide)

theorem boundg611 : Universal (edge g611) 9 :=
  ScoreSeed.by_scores ([g611p1, g611p2, g611p3] : List (Rule (edge g611))).get 9 4 5 (by decide) (PortOrder.turn_middle (D:=edge g611) (E:=edge g612) (by decide) middle160 (by decide))

def g607p3 : Rule (edge g607) :=
  labelled_rule g607 g611 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg611) (by exact @boundg10) (by decide) (by decide)

theorem boundg607 : Universal (edge g607) 11 :=
  ScoreSeed.by_scores ([g607p1, g607p2, g607p3] : List (Rule (edge g607))).get 11 5 6 (by decide) (PortOrder.turn_middle (D:=edge g607) (E:=edge g608) (by decide) middle159 (by decide))

def g603p3 : Rule (edge g603) :=
  labelled_rule g603 g607 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @boundg607) (by exact @boundg10) (by decide) (by decide)

theorem boundg603 : Universal (edge g603) 14 :=
  ScoreSeed.by_scores ([g603p2, g603p1, g603p3] : List (Rule (edge g603))).get 14 6 7 (by decide) middle158

theorem boundg602 : Universal (edge g602) 16 :=
  combine_pieces g602 g603 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7, .inl 8]).get
    14 7 (by exact @boundg603) (by exact @boundg4) (by decide) (by decide)

def g601p7 : Rule (edge g601) :=
  labelled_rule g601 g602 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12, .inl 13]).get
    16 1 (by exact @boundg602) (by exact @boundg2) (by decide) (by decide)

def g619 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (2,14), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

noncomputable def middle162grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle162 : PortOrder.Middle (edge g619) 25 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g619) middle162grade 25 10 13 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (14,2,true,0), (12,6,true,0), (5,1,true,0), (13,0,false,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g619) (edge g2) middle162grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g620 : Edges 14 := [(0,1), (0,5), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

theorem boundg620 : Universal (edge g620) 15 :=
  combine_pieces g620 g536 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 2]).get
    15 3 (by exact @boundg536) (by exact @boundg7) (by decide) (by decide)

def g619p2 : Rule (edge g619) :=
  labelled_rule g619 g10 g620 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg10) (by exact @boundg620) (by decide) (by decide)

def g621 : Edges 13 := [(0,4), (1,2), (1,3), (1,12), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg621 : Universal (edge g621) 15 :=
  combine_pieces g621 g43 g49 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 3]).get
    12 6 (by exact @boundg43) (by exact @boundg49) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
