import Sumner_PilotChildren05

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g204 : Edges 11 := [(0,1), (0,10), (1,3), (2,1), (4,5), (4,6), (4,7), (8,4), (9,0)]

theorem boundg204 : Universal (edge g204) 12 :=
  combine_pieces g204 g4 g156 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 7 (by exact @boundg4) (by exact @boundg156) (by decide) (by decide)

def g202p4 : Rule (edge g202) :=
  labelled_rule g202 g204 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9, .inl 10]).get
    12 1 (by exact @boundg204) (by exact @boundg2) (by decide) (by decide)

def g202p2 : Rule (edge g202) :=
  labelled_rule g202 g10 g171 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg10) (by exact @boundg171) (by decide) (by decide)

def g205 : Edges 12 := [(0,1), (0,3), (0,11), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

noncomputable def middle47grade : Fin 12 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle47 : PortOrder.Middle (edge g205) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g205) middle47grade 17 7 9 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (0,3,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (7,4,true,0), (9,3,true,0), (10,0,false,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g205) (edge g2) middle47grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g206 : Edges 10 := [(0,1), (0,9), (2,1), (3,4), (3,5), (3,6), (7,3), (8,0)]

theorem boundg206 : Universal (edge g206) 10 :=
  combine_pieces g206 g4 g159 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 5 (by exact @boundg4) (by exact @boundg159) (by decide) (by decide)

def g205p3 : Rule (edge g205) :=
  labelled_rule g205 g206 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    10 1 (by exact @boundg206) (by exact @boundg2) (by decide) (by decide)

def g207 : Edges 10 := [(0,1), (0,3), (0,9), (2,1), (3,7), (8,0)]

def g208 : Edges 7 := [(0,1), (0,3), (0,6), (2,1), (3,4), (5,0)]

noncomputable def middle48grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle48 : PortOrder.Middle (edge g208) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g208) middle48grade 9 4 4 {0}
    [(1,0,true,0), (3,0,true,0), (6,0,true,0), (2,1,false,0), (4,3,true,0), (5,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g208) (edge g2) middle48grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g209 : Edges 5 := [(1,0), (2,3)]

theorem boundg209 : Universal (edge g209) 5 :=
  combine_pieces g209 g14 g176 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2]).get
    2 3 (by exact @boundg14) (by exact @boundg176) (by decide) (by decide)

def g208p0 : Rule (edge g208) :=
  labelled_rule g208 g2 g209 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg209) (by decide) (by decide)

def g210 : Edges 6 := [(0,2), (0,5), (2,3), (4,0)]

theorem boundg210 : Universal (edge g210) 6 :=
  combine_pieces g210 g146 g2 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg146) (by exact @boundg2) (by decide) (by decide)

def g208p1 : Rule (edge g208) :=
  labelled_rule g208 g210 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg210) (by exact @boundg10) (by decide) (by decide)

def g208p2 : Rule (edge g208) :=
  labelled_rule g208 g10 g177 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg10) (by exact @boundg177) (by decide) (by decide)

def g208p3 : Rule (edge g208) :=
  labelled_rule g208 g159 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3, .inl 4]).get
    5 1 (by exact @boundg159) (by exact @boundg2) (by decide) (by decide)

theorem boundg208 : Universal (edge g208) 9 :=
  ScoreSeed.by_scores ([g208p0, g208p1, g208p2, g208p3] : List (Rule (edge g208))).get 9 4 4 (by decide) middle48

theorem boundg207 : Universal (edge g207) 10 :=
  combine_pieces g207 g208 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg208) (by exact @boundg7) (by decide) (by decide)

def g205p4 : Rule (edge g205) :=
  labelled_rule g205 g2 g207 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg207) (by decide) (by decide)

def g211 : Edges 11 := [(0,2), (0,10), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0)]

theorem boundg211 : Universal (edge g211) 14 :=
  combine_pieces g211 g143 g2 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg143) (by exact @boundg2) (by decide) (by decide)

def g205p1 : Rule (edge g205) :=
  labelled_rule g205 g211 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg211) (by exact @boundg10) (by decide) (by decide)

def g205p2 : Rule (edge g205) :=
  labelled_rule g205 g10 g183 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg10) (by exact @boundg183) (by decide) (by decide)

theorem boundg205 : Universal (edge g205) 17 :=
  ScoreSeed.by_scores ([g205p3, g205p4, g205p1, g205p2] : List (Rule (edge g205))).get 17 7 9 (by decide) middle47

def g202p3 : Rule (edge g202) :=
  labelled_rule g202 g205 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg205) (by exact @boundg10) (by decide) (by decide)

theorem boundg202 : Universal (edge g202) 19 :=
  ScoreSeed.by_scores ([g202p0, g202p4, g202p2, g202p3] : List (Rule (edge g202))).get 19 7 10 (by decide) middle46

def g199p3 : Rule (edge g199) :=
  labelled_rule g199 g10 g202 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg10) (by exact @boundg202) (by decide) (by decide)

def g212 : Edges 13 := [(0,1), (0,4), (0,12), (2,1), (3,2), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

noncomputable def middle49grade : Fin 13 → ℕ := ([0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle49 : PortOrder.Middle (edge g212) 19 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g212) middle49grade 19 7 10 {4}
    [(0,4,false,0), (5,4,false,0), (1,0,true,0), (12,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (2,1,false,0), (3,2,false,0), (10,4,true,0), (11,0,false,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g212) (edge g2) middle49grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g213 : Edges 11 := [(1,0), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4)]

theorem boundg213 : Universal (edge g213) 11 :=
  combine_pieces g213 g93 g161 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 3]).get
    11 4 (by exact @boundg93) (by exact @boundg161) (by decide) (by decide)

def g212p0 : Rule (edge g212) :=
  labelled_rule g212 g2 g213 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg213) (by decide) (by decide)

def g214 : Edges 11 := [(0,1), (0,10), (2,1), (3,2), (4,5), (4,6), (4,7), (8,4), (9,0)]

theorem boundg214 : Universal (edge g214) 12 :=
  combine_pieces g214 g4 g160 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 7 (by exact @boundg4) (by exact @boundg160) (by decide) (by decide)

def g212p4 : Rule (edge g212) :=
  labelled_rule g212 g214 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9, .inl 10]).get
    12 1 (by exact @boundg214) (by exact @boundg2) (by decide) (by decide)

def g215 : Edges 12 := [(0,3), (0,11), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

theorem boundg215 : Universal (edge g215) 14 :=
  combine_pieces g215 g143 g14 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg143) (by exact @boundg14) (by decide) (by decide)

def g212p1 : Rule (edge g212) :=
  labelled_rule g212 g215 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg215) (by exact @boundg10) (by decide) (by decide)

def g212p3 : Rule (edge g212) :=
  labelled_rule g212 g10 g205 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg10) (by exact @boundg205) (by decide) (by decide)

theorem boundg212 : Universal (edge g212) 19 :=
  ScoreSeed.by_scores ([g212p0, g212p4, g212p1, g212p3] : List (Rule (edge g212))).get 19 7 10 (by decide) middle49

def g199p4 : Rule (edge g199) :=
  labelled_rule g199 g212 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg212) (by exact @boundg10) (by decide) (by decide)

theorem boundg199 : Universal (edge g199) 21 :=
  ScoreSeed.by_scores ([g199p0, g199p5, g199p3, g199p4] : List (Rule (edge g199))).get 21 8 11 (by decide) middle45

def g196p3 : Rule (edge g196) :=
  labelled_rule g196 g199 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg199) (by exact @boundg10) (by decide) (by decide)

def g216 : Edges 14 := [(0,1), (0,5), (0,13), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

noncomputable def middle50grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle50 : PortOrder.Middle (edge g216) 22 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g216) middle50grade 22 8 11 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (0,5,false,0), (1,0,true,0), (13,0,true,0), (2,1,false,0), (3,2,true,0), (11,5,true,0), (4,1,true,0), (9,6,true,0), (10,6,false,0), (12,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g216) (edge g2) middle50grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g217 : Edges 12 := [(0,3), (1,0), (1,2), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5)]

theorem boundg217 : Universal (edge g217) 12 :=
  combine_pieces g217 g93 g163 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    11 5 (by exact @boundg93) (by exact @boundg163) (by decide) (by decide)

def g216p0 : Rule (edge g216) :=
  labelled_rule g216 g2 g217 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg2) (by exact @boundg217) (by decide) (by decide)

def g218 : Edges 12 := [(0,3), (0,11), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

theorem boundg218 : Universal (edge g218) 14 :=
  combine_pieces g218 g143 g9 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg143) (by exact @boundg9) (by decide) (by decide)

def g216p1 : Rule (edge g216) :=
  labelled_rule g216 g218 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 1 (by exact @boundg218) (by exact @boundg2) (by decide) (by decide)

def g219 : Edges 13 := [(0,1), (0,4), (0,12), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg219 : Universal (edge g219) 17 :=
  combine_pieces g219 g171 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 1 (by exact @boundg171) (by exact @boundg2) (by decide) (by decide)

def g216p2 : Rule (edge g216) :=
  labelled_rule g216 g10 g219 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @boundg10) (by exact @boundg219) (by decide) (by decide)

def g216p3 : Rule (edge g216) :=
  labelled_rule g216 g202 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg202) (by exact @boundg10) (by decide) (by decide)

theorem boundg216 : Universal (edge g216) 22 :=
  ScoreSeed.by_scores ([g216p0, g216p1, g216p2, g216p3] : List (Rule (edge g216))).get 22 8 11 (by decide) middle50

def g196p4 : Rule (edge g196) :=
  labelled_rule g196 g10 g216 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg10) (by exact @boundg216) (by decide) (by decide)

theorem boundg196 : Universal (edge g196) 23 :=
  ScoreSeed.by_scores ([g196p0, g196p1, g196p3, g196p4] : List (Rule (edge g196))).get 23 9 12 (by decide) middle44

def g191p3 : Rule (edge g191) :=
  labelled_rule g191 g196 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg196) (by exact @boundg10) (by decide) (by decide)

def g220 : Edges 15 := [(0,1), (0,6), (0,14), (1,5), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

noncomputable def middle51grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle51 : PortOrder.Middle (edge g220) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g220) middle51grade 24 10 13 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (0,6,false,0), (1,0,true,0), (14,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (12,6,true,0), (5,1,true,0), (13,0,false,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g220) (edge g2) middle51grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g221 : Edges 13 := [(0,4), (1,0), (1,2), (1,3), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6)]

def g222 : Edges 6 := [(0,4), (1,0), (1,2), (1,3)]

theorem boundg222 : Universal (edge g222) 7 :=
  combine_pieces g222 g81 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    7 1 (by exact @boundg81) (by exact @boundg2) (by decide) (by decide)

theorem boundg221 : Universal (edge g221) 14 :=
  combine_pieces g221 g93 g222 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5]).get
    11 7 (by exact @boundg93) (by exact @boundg222) (by decide) (by decide)

def g220p0 : Rule (edge g220) :=
  labelled_rule g220 g2 g221 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12)]).get
    1 14 (by exact @boundg2) (by exact @boundg221) (by decide) (by decide)

def g223 : Edges 13 := [(0,4), (0,12), (1,2), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg223 : Universal (edge g223) 14 :=
  combine_pieces g223 g143 g42 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg143) (by exact @boundg42) (by decide) (by decide)

def g220p1 : Rule (edge g220) :=
  labelled_rule g220 g223 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 1 (by exact @boundg223) (by exact @boundg2) (by decide) (by decide)

def g224 : Edges 14 := [(0,1), (0,5), (0,13), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

theorem boundg224 : Universal (edge g224) 17 :=
  combine_pieces g224 g171 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 2 (by exact @boundg171) (by exact @boundg8) (by decide) (by decide)

def g220p2 : Rule (edge g220) :=
  labelled_rule g220 g10 g224 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg10) (by exact @boundg224) (by decide) (by decide)

def g220p3 : Rule (edge g220) :=
  labelled_rule g220 g216 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg216) (by exact @boundg10) (by decide) (by decide)

theorem boundg220 : Universal (edge g220) 24 :=
  ScoreSeed.by_scores ([g220p0, g220p1, g220p2, g220p3] : List (Rule (edge g220))).get 24 10 13 (by decide) middle51

def g191p5 : Rule (edge g191) :=
  labelled_rule g191 g10 g220 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg10) (by exact @boundg220) (by decide) (by decide)

theorem boundg191 : Universal (edge g191) 25 :=
  ScoreSeed.by_scores ([g191p0, g191p1, g191p3, g191p5] : List (Rule (edge g191))).get 25 10 14 (by decide) (PortOrder.turn_middle (D:=edge g191) (E:=edge g192) (by decide) middle43 (by decide))

def g141p3 : Rule (edge g141) :=
  labelled_rule g141 g191 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 0 (by exact @boundg191) (by exact @boundg10) (by decide) (by decide)

def g225 : Edges 16 := [(0,1), (0,7), (0,15), (1,6), (2,1), (2,3), (2,4), (2,5), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0)]

noncomputable def middle52grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle52 : PortOrder.Middle (edge g225) 27 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g225) middle52grade 27 11 15 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (0,7,false,0), (1,0,true,0), (15,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (13,7,true,0), (6,1,true,0), (14,0,false,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g225) (edge g2) middle52grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g226 : Edges 14 := [(0,5), (0,13), (1,2), (1,3), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

theorem boundg226 : Universal (edge g226) 16 :=
  combine_pieces g226 g143 g49 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 6 (by exact @boundg143) (by exact @boundg49) (by decide) (by decide)

def g225p1 : Rule (edge g225) :=
  labelled_rule g225 g226 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg226) (by exact @boundg2) (by decide) (by decide)

def g225p2 : Rule (edge g225) :=
  labelled_rule g225 g10 g170 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg10) (by exact @boundg170) (by decide) (by decide)

def g225p3 : Rule (edge g225) :=
  labelled_rule g225 g220 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg220) (by exact @boundg10) (by decide) (by decide)

def g227 : Edges 14 := [(0,1), (0,7), (0,13), (1,6), (2,1), (2,3), (2,4), (2,5), (7,11), (12,0)]

def g228 : Edges 11 := [(0,1), (0,7), (0,10), (1,6), (2,1), (2,3), (2,4), (2,5), (7,8), (9,0)]

noncomputable def middle53grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle53 : PortOrder.Middle (edge g228) 16 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g228) middle53grade 16 7 9 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (10,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,true,0), (9,0,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g228) (edge g2) middle53grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g229 : Edges 9 := [(0,5), (0,8), (1,2), (1,3), (1,4), (5,6), (7,0)]

theorem boundg229 : Universal (edge g229) 9 :=
  combine_pieces g229 g49 g146 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 5 (by exact @boundg49) (by exact @boundg146) (by decide) (by decide)

def g228p1 : Rule (edge g228) :=
  labelled_rule g228 g229 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 1 (by exact @boundg229) (by exact @boundg2) (by decide) (by decide)

def g230 : Edges 10 := [(0,1), (0,6), (0,9), (1,5), (6,7), (8,0)]

theorem boundg230 : Universal (edge g230) 10 :=
  combine_pieces g230 g174 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg174) (by exact @boundg7) (by decide) (by decide)

def g228p2 : Rule (edge g228) :=
  labelled_rule g228 g10 g230 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg10) (by exact @boundg230) (by decide) (by decide)

def g231 : Edges 10 := [(0,1), (0,6), (0,9), (1,5), (2,1), (2,3), (2,4), (6,7), (8,0)]

noncomputable def middle54grade : Fin 10 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle54 : PortOrder.Middle (edge g231) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g231) middle54grade 14 6 7 {0}
    [(1,0,true,0), (6,0,true,0), (9,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (5,1,true,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g231) (edge g2) middle54grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g232 : Edges 8 := [(0,4), (1,0), (1,2), (1,3), (5,6)]

theorem boundg232 : Universal (edge g232) 8 :=
  combine_pieces g232 g81 g176 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    7 3 (by exact @boundg81) (by exact @boundg176) (by decide) (by decide)

def g231p0 : Rule (edge g231) :=
  labelled_rule g231 g2 g232 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg232) (by decide) (by decide)

def g233 : Edges 8 := [(0,4), (0,7), (1,2), (1,3), (4,5), (6,0)]

theorem boundg233 : Universal (edge g233) 8 :=
  combine_pieces g233 g42 g146 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 5 (by exact @boundg42) (by exact @boundg146) (by decide) (by decide)

def g231p1 : Rule (edge g231) :=
  labelled_rule g231 g233 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg233) (by exact @boundg2) (by decide) (by decide)

def g234 : Edges 9 := [(0,1), (0,5), (0,8), (1,4), (5,6), (7,0)]

theorem boundg234 : Universal (edge g234) 9 :=
  combine_pieces g234 g174 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 2 (by exact @boundg174) (by exact @boundg8) (by decide) (by decide)

def g231p2 : Rule (edge g231) :=
  labelled_rule g231 g10 g234 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg10) (by exact @boundg234) (by decide) (by decide)

def g235 : Edges 9 := [(0,1), (0,5), (0,8), (1,4), (2,1), (2,3), (5,6), (7,0)]

noncomputable def middle55grade : Fin 9 → ℕ := ([6, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle55 : PortOrder.Middle (edge g235) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g235) middle55grade 12 5 6 {0}
    [(1,0,true,0), (5,0,true,0), (8,0,true,0), (2,1,false,0), (3,2,true,0), (6,5,true,0), (4,1,true,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g235) (edge g2) middle55grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g236 : Edges 7 := [(0,3), (1,0), (1,2), (4,5)]

theorem boundg236 : Universal (edge g236) 7 :=
  combine_pieces g236 g22 g176 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2]).get
    4 3 (by exact @boundg22) (by exact @boundg176) (by decide) (by decide)

def g235p0 : Rule (edge g235) :=
  labelled_rule g235 g2 g236 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg236) (by decide) (by decide)

def g237 : Edges 7 := [(0,3), (0,6), (1,2), (3,4), (5,0)]

theorem boundg237 : Universal (edge g237) 7 :=
  combine_pieces g237 g146 g9 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg146) (by exact @boundg9) (by decide) (by decide)

def g235p1 : Rule (edge g235) :=
  labelled_rule g235 g237 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg237) (by exact @boundg2) (by decide) (by decide)

def g238 : Edges 8 := [(0,1), (0,4), (0,7), (1,3), (4,5), (6,0)]

theorem boundg238 : Universal (edge g238) 9 :=
  combine_pieces g238 g174 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 1 (by exact @boundg174) (by exact @boundg2) (by decide) (by decide)

def g235p2 : Rule (edge g235) :=
  labelled_rule g235 g10 g238 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg10) (by exact @boundg238) (by decide) (by decide)

def g239 : Edges 8 := [(0,1), (0,4), (0,7), (1,3), (2,1), (4,5), (6,0)]

noncomputable def middle56grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle56 : PortOrder.Middle (edge g239) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g239) middle56grade 10 4 5 {0}
    [(1,0,true,0), (4,0,true,0), (7,0,true,0), (2,1,false,0), (5,4,true,0), (3,1,true,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g239) (edge g2) middle56grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g240 : Edges 6 := [(0,2), (1,0), (3,4)]

theorem boundg240 : Universal (edge g240) 6 :=
  combine_pieces g240 g23 g176 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2]).get
    3 3 (by exact @boundg23) (by exact @boundg176) (by decide) (by decide)

def g239p0 : Rule (edge g239) :=
  labelled_rule g239 g2 g240 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg240) (by decide) (by decide)

def g239p1 : Rule (edge g239) :=
  labelled_rule g239 g210 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg210) (by exact @boundg2) (by decide) (by decide)

def g239p2 : Rule (edge g239) :=
  labelled_rule g239 g10 g174 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg10) (by exact @boundg174) (by decide) (by decide)

def g239p3 : Rule (edge g239) :=
  labelled_rule g239 g208 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg208) (by exact @boundg10) (by decide) (by decide)

theorem boundg239 : Universal (edge g239) 10 :=
  ScoreSeed.by_scores ([g239p0, g239p1, g239p2, g239p3] : List (Rule (edge g239))).get 10 4 5 (by decide) middle56

def g235p3 : Rule (edge g235) :=
  labelled_rule g235 g239 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg239) (by exact @boundg10) (by decide) (by decide)

theorem boundg235 : Universal (edge g235) 12 :=
  ScoreSeed.by_scores ([g235p0, g235p1, g235p2, g235p3] : List (Rule (edge g235))).get 12 5 6 (by decide) middle55

def g231p3 : Rule (edge g231) :=
  labelled_rule g231 g235 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg235) (by exact @boundg10) (by decide) (by decide)

theorem boundg231 : Universal (edge g231) 14 :=
  ScoreSeed.by_scores ([g231p0, g231p1, g231p2, g231p3] : List (Rule (edge g231))).get 14 6 7 (by decide) middle54

def g228p3 : Rule (edge g228) :=
  labelled_rule g228 g231 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg231) (by exact @boundg10) (by decide) (by decide)

theorem boundg228 : Universal (edge g228) 16 :=
  ScoreSeed.by_scores ([g228p1, g228p2, g228p3] : List (Rule (edge g228))).get 16 7 9 (by decide) middle53

theorem boundg227 : Universal (edge g227) 16 :=
  combine_pieces g227 g228 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @boundg228) (by exact @boundg7) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
