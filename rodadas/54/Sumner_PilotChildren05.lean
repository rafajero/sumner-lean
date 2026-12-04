import Sumner_PilotChildren04

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g150p4 : Rule (edge g150) :=
  labelled_rule g150 g10 g162 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg10) (by exact @boundg162) (by decide) (by decide)

theorem boundg150 : Universal (edge g150) 10 :=
  ScoreSeed.by_scores ([g150p0, g150p1, g150p3, g150p4] : List (Rule (edge g150))).get 10 4 5 (by decide) middle31

def g147p3 : Rule (edge g147) :=
  labelled_rule g147 g150 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg150) (by exact @boundg10) (by decide) (by decide)

def g166 : Edges 8 := [(0,1), (0,7), (1,5), (2,1), (2,3), (2,4), (6,0)]

noncomputable def middle36grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle36 : PortOrder.Middle (edge g166) 11 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g166) middle36grade 11 5 6 {0}
    [(1,0,true,0), (7,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (6,0,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g166) (edge g2) middle36grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g167 : Edges 6 := [(0,5), (1,2), (1,3), (4,0)]

theorem boundg167 : Universal (edge g167) 6 :=
  combine_pieces g167 g42 g23 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2]).get
    4 3 (by exact @boundg42) (by exact @boundg23) (by decide) (by decide)

def g166p1 : Rule (edge g166) :=
  labelled_rule g166 g167 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5]).get
    6 1 (by exact @boundg167) (by exact @boundg2) (by decide) (by decide)

def g166p2 : Rule (edge g166) :=
  labelled_rule g166 g10 g149 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg10) (by exact @boundg149) (by decide) (by decide)

def g166p3 : Rule (edge g166) :=
  labelled_rule g166 g162 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg162) (by exact @boundg10) (by decide) (by decide)

theorem boundg166 : Universal (edge g166) 11 :=
  ScoreSeed.by_scores ([g166p1, g166p2, g166p3] : List (Rule (edge g166))).get 11 5 6 (by decide) middle36

def g147p5 : Rule (edge g147) :=
  labelled_rule g147 g10 g166 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg10) (by exact @boundg166) (by decide) (by decide)

theorem boundg147 : Universal (edge g147) 12 :=
  ScoreSeed.by_scores ([g147p1, g147p2, g147p3, g147p5] : List (Rule (edge g147))).get 12 5 6 (by decide) middle30

def g143p3 : Rule (edge g143) :=
  labelled_rule g143 g147 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg147) (by exact @boundg10) (by decide) (by decide)

def g168 : Edges 9 := [(0,1), (0,8), (1,6), (2,1), (2,3), (2,4), (2,5), (7,0)]

noncomputable def middle37grade : Fin 9 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle37 : PortOrder.Middle (edge g168) 13 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g168) middle37grade 13 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (8,0,true,0), (7,0,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g168) (edge g2) middle37grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g169 : Edges 7 := [(0,6), (1,2), (1,3), (1,4), (5,0)]

theorem boundg169 : Universal (edge g169) 7 :=
  combine_pieces g169 g49 g23 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2]).get
    6 3 (by exact @boundg49) (by exact @boundg23) (by decide) (by decide)

def g168p1 : Rule (edge g168) :=
  labelled_rule g168 g169 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    7 1 (by exact @boundg169) (by exact @boundg2) (by decide) (by decide)

def g168p2 : Rule (edge g168) :=
  labelled_rule g168 g10 g145 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg145) (by decide) (by decide)

def g168p3 : Rule (edge g168) :=
  labelled_rule g168 g166 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @boundg166) (by exact @boundg10) (by decide) (by decide)

theorem boundg168 : Universal (edge g168) 13 :=
  ScoreSeed.by_scores ([g168p1, g168p2, g168p3] : List (Rule (edge g168))).get 13 6 7 (by decide) middle37

def g143p6 : Rule (edge g143) :=
  labelled_rule g143 g10 g168 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg10) (by exact @boundg168) (by decide) (by decide)

theorem boundg143 : Universal (edge g143) 14 :=
  ScoreSeed.by_scores ([g143p1, g143p2, g143p3, g143p6] : List (Rule (edge g143))).get 14 6 7 (by decide) middle29

theorem boundg142 : Universal (edge g142) 17 :=
  combine_pieces g142 g143 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 7 (by exact @boundg143) (by exact @boundg4) (by decide) (by decide)

def g141p1 : Rule (edge g141) :=
  labelled_rule g141 g142 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 1 (by exact @boundg142) (by exact @boundg2) (by decide) (by decide)

def g170 : Edges 15 := [(0,1), (0,6), (0,14), (1,5), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

def g171 : Edges 12 := [(0,1), (0,3), (0,11), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

noncomputable def middle38grade : Fin 12 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle38 : PortOrder.Middle (edge g171) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g171) middle38grade 17 7 9 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (11,0,true,0), (2,1,true,0), (9,3,true,0), (10,0,false,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g171) (edge g2) middle38grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g172 : Edges 10 := [(0,1), (0,9), (1,2), (3,4), (3,5), (3,6), (7,3), (8,0)]

theorem boundg172 : Universal (edge g172) 10 :=
  combine_pieces g172 g4 g146 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 5 (by exact @boundg4) (by exact @boundg146) (by decide) (by decide)

def g171p3 : Rule (edge g171) :=
  labelled_rule g171 g172 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    10 1 (by exact @boundg172) (by exact @boundg2) (by decide) (by decide)

def g173 : Edges 10 := [(0,1), (0,3), (0,9), (1,2), (3,7), (8,0)]

def g174 : Edges 7 := [(0,1), (0,3), (0,6), (1,2), (3,4), (5,0)]

noncomputable def middle39grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle39 : PortOrder.Middle (edge g174) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g174) middle39grade 9 4 4 {0}
    [(1,0,true,0), (3,0,true,0), (6,0,true,0), (2,1,true,0), (4,3,true,0), (5,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g174) (edge g2) middle39grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g175 : Edges 5 := [(0,1), (2,3)]

def g176 : Edges 3 := [(0,1)]

theorem boundg176 : Universal (edge g176) 3 :=
  combine_pieces g176 g9 g2 ([.inl 0, .inl 1, .inr 0]).get
    2 1 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

theorem boundg175 : Universal (edge g175) 5 :=
  combine_pieces g175 g9 g176 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2]).get
    2 3 (by exact @boundg9) (by exact @boundg176) (by decide) (by decide)

def g174p0 : Rule (edge g174) :=
  labelled_rule g174 g2 g175 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg175) (by decide) (by decide)

def g174p1 : Rule (edge g174) :=
  labelled_rule g174 g146 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg146) (by exact @boundg2) (by decide) (by decide)

def g177 : Edges 6 := [(0,1), (0,2), (0,5), (2,3), (4,0)]

def g178 : Edges 4 := [(1,2)]

theorem boundg178 : Universal (edge g178) 4 :=
  combine_pieces g178 g2 g176 ([.inl 0, .inr 0, .inr 1, .inr 2]).get
    1 3 (by exact @boundg2) (by exact @boundg176) (by decide) (by decide)

def g177p0 : Rule (edge g177) :=
  labelled_rule g177 g2 g178 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg178) (by decide) (by decide)

def g179 : Edges 5 := [(0,1), (0,2), (0,4), (2,3)]

def g180 : Edges 4 := [(0,1), (0,3), (1,2)]

def g180p1 : Rule (edge g180) :=
  labelled_rule g180 g9 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1]).get
    2 1 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

def g181 : Edges 3 := [(0,1), (1,2)]

theorem boundg181 : Universal (edge g181) 3 :=
  linear g181 ([0, 1, 2]).get (by decide) (by decide)

def g180p3 : Rule (edge g180) :=
  labelled_rule g180 g181 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ())]).get
    3 0 (by exact @boundg181) (by exact @boundg10) (by decide) (by decide)

theorem boundg180 : Universal (edge g180) 4 :=
  by_window ([g180p1, g180p3] : List (Rule (edge g180))).get 4 2 0 (by decide) (by decide)

def g179p1 : Rule (edge g179) :=
  labelled_rule g179 g180 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3]).get
    4 0 (by exact @boundg180) (by exact @boundg10) (by decide) (by decide)

noncomputable def a2roles : Fin 5 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 0 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inl true, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g179) :=
  PortOrder.labelled g179 (PortOrder.four 0 2 0 1) (PortOrder.four 0 2 0 1) (PortOrder.four 0 2 0 3)
    (PortOrder.forests g10 g8 g10 g2) (PortOrder.four_bounds g10 g8 g10 g2 (by exact @boundg10) (by exact @boundg8) (by exact @boundg10) (by exact @boundg2))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g179.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g10 g8 g10 g2) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg179 : Universal (edge g179) 7 :=
  PortOrder.by_crossing ([g179p1] : List (Rule (edge g179))).get ([a2] : List (PortOrder.Rule (edge g179))).get 7 3 (by decide) (by decide) (by decide)

def g177p4 : Rule (edge g177) :=
  labelled_rule g177 g10 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 7 (by exact @boundg10) (by exact @boundg179) (by decide) (by decide)

theorem boundg177 : Universal (edge g177) 8 :=
  by_window ([g177p0, g177p4] : List (Rule (edge g177))).get 8 0 4 (by decide) (by decide)

def g174p2 : Rule (edge g174) :=
  labelled_rule g174 g177 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg177) (by exact @boundg10) (by decide) (by decide)

def g182 : Edges 6 := [(0,1), (0,3), (0,5), (1,2), (3,4)]

def g182p1 : Rule (edge g182) :=
  labelled_rule g182 g180 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3]).get
    4 1 (by exact @boundg180) (by exact @boundg2) (by decide) (by decide)

def g182p2 : Rule (edge g182) :=
  labelled_rule g182 g179 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4]).get
    7 0 (by exact @boundg179) (by exact @boundg10) (by decide) (by decide)

theorem boundg182 : Universal (edge g182) 8 :=
  by_window ([g182p1, g182p2] : List (Rule (edge g182))).get 8 4 0 (by decide) (by decide)

def g174p5 : Rule (edge g174) :=
  labelled_rule g174 g10 g182 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 8 (by exact @boundg10) (by exact @boundg182) (by decide) (by decide)

theorem boundg174 : Universal (edge g174) 9 :=
  ScoreSeed.by_scores ([g174p0, g174p1, g174p2, g174p5] : List (Rule (edge g174))).get 9 4 4 (by decide) middle39

theorem boundg173 : Universal (edge g173) 10 :=
  combine_pieces g173 g174 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg174) (by exact @boundg7) (by decide) (by decide)

def g171p4 : Rule (edge g171) :=
  labelled_rule g171 g2 g173 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg173) (by decide) (by decide)

def g183 : Edges 11 := [(0,1), (0,2), (0,10), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0)]

noncomputable def middle40grade : Fin 11 → ℕ := ([0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle40 : PortOrder.Middle (edge g183) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g183) middle40grade 16 6 8 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (0,2,false,0), (1,0,true,0), (10,0,true,0), (6,3,true,0), (8,2,true,0), (7,3,false,0), (9,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g183) (edge g2) middle40grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g184 : Edges 9 := [(0,1), (0,2), (0,8), (2,6), (7,0)]

theorem boundg184 : Universal (edge g184) 9 :=
  combine_pieces g184 g177 g7 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg177) (by exact @boundg7) (by decide) (by decide)

def g183p3 : Rule (edge g183) :=
  labelled_rule g183 g2 g184 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg2) (by exact @boundg184) (by decide) (by decide)

def g185 : Edges 9 := [(0,1), (0,8), (2,3), (2,4), (2,5), (6,2), (7,0)]

def g186 : Edges 4 := [(0,1), (0,3), (2,0)]

def g186p0 : Rule (edge g186) :=
  labelled_rule g186 g2 g8 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inr (.inl 1)]).get
    1 2 (by exact @boundg2) (by exact @boundg8) (by decide) (by decide)

theorem boundg186 : Universal (edge g186) 5 :=
  by_window ([g186p0] : List (Rule (edge g186))).get 5 1 2 (by decide) (by decide)

theorem boundg185 : Universal (edge g185) 10 :=
  combine_pieces g185 g4 g186 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3]).get
    7 5 (by exact @boundg4) (by exact @boundg186) (by decide) (by decide)

def g183p2 : Rule (edge g183) :=
  labelled_rule g183 g185 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    10 1 (by exact @boundg185) (by exact @boundg2) (by decide) (by decide)

def g183p1 : Rule (edge g183) :=
  labelled_rule g183 g143 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg143) (by exact @boundg10) (by decide) (by decide)

def g187 : Edges 10 := [(0,1), (0,2), (0,9), (2,7), (3,2), (3,4), (3,5), (3,6), (8,0)]

noncomputable def middle41grade : Fin 10 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle41 : PortOrder.Middle (edge g187) 15 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g187) middle41grade 15 6 8 {0}
    [(1,0,true,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,0,true,0), (7,2,true,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g187) (edge g2) middle41grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g187p3 : Rule (edge g187) :=
  labelled_rule g187 g10 g184 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg10) (by exact @boundg184) (by decide) (by decide)

def g188 : Edges 8 := [(0,1), (0,7), (2,3), (2,4), (2,5), (6,0)]

theorem boundg188 : Universal (edge g188) 9 :=
  combine_pieces g188 g49 g186 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3]).get
    6 5 (by exact @boundg49) (by exact @boundg186) (by decide) (by decide)

def g187p2 : Rule (edge g187) :=
  labelled_rule g187 g188 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7]).get
    9 1 (by exact @boundg188) (by exact @boundg2) (by decide) (by decide)

def g187p1 : Rule (edge g187) :=
  labelled_rule g187 g168 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 0 (by exact @boundg168) (by exact @boundg10) (by decide) (by decide)

theorem boundg187 : Universal (edge g187) 15 :=
  ScoreSeed.by_scores ([g187p3, g187p2, g187p1] : List (Rule (edge g187))).get 15 6 8 (by decide) middle41

def g183p7 : Rule (edge g183) :=
  labelled_rule g183 g10 g187 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @boundg10) (by exact @boundg187) (by decide) (by decide)

theorem boundg183 : Universal (edge g183) 16 :=
  ScoreSeed.by_scores ([g183p3, g183p2, g183p1, g183p7] : List (Rule (edge g183))).get 16 6 8 (by decide) middle40

def g171p2 : Rule (edge g171) :=
  labelled_rule g171 g183 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg183) (by exact @boundg10) (by decide) (by decide)

def g189 : Edges 11 := [(0,1), (0,3), (0,10), (1,2), (3,8), (4,3), (4,5), (4,6), (4,7), (9,0)]

noncomputable def middle42grade : Fin 11 → ℕ := ([0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle42 : PortOrder.Middle (edge g189) 16 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g189) middle42grade 16 7 9 {3}
    [(0,3,false,0), (4,3,false,0), (1,0,true,0), (10,0,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (2,1,true,0), (9,0,false,0), (8,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g189) (edge g2) middle42grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g190 : Edges 9 := [(0,1), (0,8), (1,2), (3,4), (3,5), (3,6), (7,0)]

theorem boundg190 : Universal (edge g190) 9 :=
  combine_pieces g190 g49 g146 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4]).get
    6 5 (by exact @boundg49) (by exact @boundg146) (by decide) (by decide)

def g189p3 : Rule (edge g189) :=
  labelled_rule g189 g190 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    9 1 (by exact @boundg190) (by exact @boundg2) (by decide) (by decide)

def g189p4 : Rule (edge g189) :=
  labelled_rule g189 g10 g173 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg10) (by exact @boundg173) (by decide) (by decide)

def g189p2 : Rule (edge g189) :=
  labelled_rule g189 g187 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 0 (by exact @boundg187) (by exact @boundg10) (by decide) (by decide)

theorem boundg189 : Universal (edge g189) 16 :=
  ScoreSeed.by_scores ([g189p3, g189p4, g189p2] : List (Rule (edge g189))).get 16 7 9 (by decide) middle42

def g171p8 : Rule (edge g171) :=
  labelled_rule g171 g10 g189 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg10) (by exact @boundg189) (by decide) (by decide)

theorem boundg171 : Universal (edge g171) 17 :=
  ScoreSeed.by_scores ([g171p3, g171p4, g171p2, g171p8] : List (Rule (edge g171))).get 17 7 9 (by decide) middle38

theorem boundg170 : Universal (edge g170) 17 :=
  combine_pieces g170 g171 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @boundg171) (by exact @boundg7) (by decide) (by decide)

def g141p2 : Rule (edge g141) :=
  labelled_rule g141 g2 g170 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 17 (by exact @boundg2) (by exact @boundg170) (by decide) (by decide)

def g191 : Edges 16 := [(0,1), (0,7), (0,15), (1,6), (2,1), (2,3), (2,4), (5,2), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0)]

def g192 : Edges 16 := [(0,14), (1,0), (1,2), (2,5), (3,2), (4,2), (6,1), (7,0), (7,8), (8,12), (9,8), (10,8), (11,8), (13,7), (15,0)]

noncomputable def middle43grade : Fin 16 → ℕ := ([12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle43 : PortOrder.Middle (edge g192) 25 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g192) middle43grade 25 10 14 {0}
    [(1,0,false,0), (7,0,false,0), (15,0,false,0), (2,1,true,0), (8,7,true,0), (3,2,false,0), (4,2,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (6,1,false,0), (13,7,false,0), (5,2,true,0), (12,8,true,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g192) (edge g2) middle43grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g193 : Edges 14 := [(0,5), (1,0), (1,2), (1,3), (4,1), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7)]

def g194 : Edges 7 := [(0,5), (1,0), (1,2), (1,3), (4,1)]

theorem boundg194 : Universal (edge g194) 8 :=
  combine_pieces g194 g79 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    8 1 (by exact @boundg79) (by exact @boundg2) (by decide) (by decide)

theorem boundg193 : Universal (edge g193) 15 :=
  combine_pieces g193 g93 g194 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 6]).get
    11 8 (by exact @boundg93) (by exact @boundg194) (by decide) (by decide)

def g191p0 : Rule (edge g191) :=
  labelled_rule g191 g2 g193 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
    1 15 (by exact @boundg2) (by exact @boundg193) (by decide) (by decide)

def g195 : Edges 14 := [(0,5), (0,13), (1,2), (1,3), (4,1), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

theorem boundg195 : Universal (edge g195) 15 :=
  combine_pieces g195 g143 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 5 (by exact @boundg143) (by exact @boundg18) (by decide) (by decide)

def g191p1 : Rule (edge g191) :=
  labelled_rule g191 g195 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 1 (by exact @boundg195) (by exact @boundg2) (by decide) (by decide)

def g196 : Edges 15 := [(0,1), (0,6), (0,14), (1,5), (2,1), (2,3), (4,2), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

noncomputable def middle44grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle44 : PortOrder.Middle (edge g196) 23 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g196) middle44grade 23 9 12 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (0,6,false,0), (1,0,true,0), (14,0,true,0), (2,1,false,0), (3,2,true,0), (12,6,true,0), (5,1,true,0), (4,2,false,0), (13,0,false,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g196) (edge g2) middle44grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g197 : Edges 13 := [(0,4), (1,0), (1,2), (3,1), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6)]

theorem boundg197 : Universal (edge g197) 13 :=
  combine_pieces g197 g93 g151 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5]).get
    11 6 (by exact @boundg93) (by exact @boundg151) (by decide) (by decide)

def g196p0 : Rule (edge g196) :=
  labelled_rule g196 g2 g197 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12)]).get
    1 13 (by exact @boundg2) (by exact @boundg197) (by decide) (by decide)

def g198 : Edges 13 := [(0,4), (0,12), (1,2), (3,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg198 : Universal (edge g198) 14 :=
  combine_pieces g198 g143 g30 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg143) (by exact @boundg30) (by decide) (by decide)

def g196p1 : Rule (edge g196) :=
  labelled_rule g196 g198 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 1 (by exact @boundg198) (by exact @boundg2) (by decide) (by decide)

def g199 : Edges 14 := [(0,1), (0,5), (0,13), (1,4), (2,1), (3,2), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

noncomputable def middle45grade : Fin 14 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle45 : PortOrder.Middle (edge g199) 21 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g199) middle45grade 21 8 11 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (13,0,true,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (3,2,false,0), (11,5,true,0), (4,1,true,0), (12,0,false,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g199) (edge g2) middle45grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g200 : Edges 12 := [(0,3), (1,0), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5)]

theorem boundg200 : Universal (edge g200) 12 :=
  combine_pieces g200 g93 g154 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    11 5 (by exact @boundg93) (by exact @boundg154) (by decide) (by decide)

def g199p0 : Rule (edge g199) :=
  labelled_rule g199 g2 g200 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg2) (by exact @boundg200) (by decide) (by decide)

def g201 : Edges 12 := [(0,1), (0,11), (1,4), (2,1), (3,2), (5,6), (5,7), (5,8), (9,5), (10,0)]

theorem boundg201 : Universal (edge g201) 13 :=
  combine_pieces g201 g4 g153 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6]).get
    7 8 (by exact @boundg4) (by exact @boundg153) (by decide) (by decide)

def g199p5 : Rule (edge g199) :=
  labelled_rule g199 g201 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10, .inl 11]).get
    13 1 (by exact @boundg201) (by exact @boundg2) (by decide) (by decide)

def g202 : Edges 13 := [(0,1), (0,4), (0,12), (1,3), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

noncomputable def middle46grade : Fin 13 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle46 : PortOrder.Middle (edge g202) 19 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g202) middle46grade 19 7 10 {1}
    [(0,1,false,0), (4,0,true,0), (12,0,true,0), (5,4,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (2,1,false,0), (10,4,true,0), (3,1,true,0), (11,0,false,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g202) (edge g2) middle46grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g203 : Edges 11 := [(0,2), (1,0), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4)]

theorem boundg203 : Universal (edge g203) 11 :=
  combine_pieces g203 g93 g157 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 3]).get
    11 4 (by exact @boundg93) (by exact @boundg157) (by decide) (by decide)

def g202p0 : Rule (edge g202) :=
  labelled_rule g202 g2 g203 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg203) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
