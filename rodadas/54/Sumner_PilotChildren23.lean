import Sumner_PilotChildren22

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg827 : Universal (edge g827) 23 :=
  ScoreSeed.by_scores ([g827p1, g827p0, g827p3, g827p4] : List (Rule (edge g827))).get 23 11 13 (by decide) (PortOrder.turn_middle (D:=edge g827) (E:=edge g828) (by decide) middle204 (by decide))

def g820p3 : Rule (edge g820) :=
  labelled_rule g820 g827 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg827) (by exact @boundg10) (by decide) (by decide)

def g856 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (14,5)]

noncomputable def middle211grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle211 : PortOrder.Middle (edge g856) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g856) middle211grade 24 11 13 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (0,6,false,0), (1,0,true,0), (5,1,true,0), (2,1,false,0), (14,5,false,0), (3,2,true,0), (4,2,true,0), (13,0,false,0), (12,6,true,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g856) (edge g2) middle211grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g856p1 : Rule (edge g856) :=
  labelled_rule g856 g468 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 1)]).get
    13 2 (by exact @boundg468) (by exact @boundg14) (by decide) (by decide)

def g857 : Edges 13 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,10), (11,0), (12,5)]

theorem boundg857 : Universal (edge g857) 14 :=
  combine_pieces g857 g816 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg816) (by exact @boundg7) (by decide) (by decide)

def g856p7 : Rule (edge g856) :=
  labelled_rule g856 g2 g857 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg2) (by exact @boundg857) (by decide) (by decide)

def g856p3 : Rule (edge g856) :=
  labelled_rule g856 g852 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg852) (by exact @boundg10) (by decide) (by decide)

def g858 : Edges 14 := [(0,1), (0,5), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,4)]

theorem boundg858 : Universal (edge g858) 18 :=
  combine_pieces g858 g845 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @boundg845) (by exact @boundg8) (by decide) (by decide)

def g856p2 : Rule (edge g856) :=
  labelled_rule g856 g10 g858 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @boundg10) (by exact @boundg858) (by decide) (by decide)

theorem boundg856 : Universal (edge g856) 24 :=
  ScoreSeed.by_scores ([g856p1, g856p7, g856p3, g856p2] : List (Rule (edge g856))).get 24 11 13 (by decide) middle211

def g820p5 : Rule (edge g820) :=
  labelled_rule g820 g10 g856 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg10) (by exact @boundg856) (by decide) (by decide)

theorem boundg820 : Universal (edge g820) 26 :=
  ScoreSeed.by_scores ([g820p1, g820p8, g820p3, g820p5] : List (Rule (edge g820))).get 26 12 15 (by decide) middle202

def g799p3 : Rule (edge g799) :=
  labelled_rule g799 g820 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 0 (by exact @boundg820) (by exact @boundg10) (by decide) (by decide)

def g799p1 : Rule (edge g799) :=
  labelled_rule g799 g471 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr (.inl 1)]).get
    16 2 (by exact @boundg471) (by exact @boundg14) (by decide) (by decide)

def g859 : Edges 8 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1), (7,6)]

def g860 : Edges 6 := [(0,4), (5,4)]

theorem boundg860 : Universal (edge g860) 6 :=
  combine_pieces g860 g832 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2]).get
    4 3 (by exact @boundg832) (by exact @boundg7) (by decide) (by decide)

def g859p1 : Rule (edge g859) :=
  labelled_rule g859 g2 g860 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg860) (by decide) (by decide)

def g861 : Edges 7 := [(0,5), (1,0), (1,2), (1,3), (1,4), (6,5)]

def g861p1 : Rule (edge g861) :=
  labelled_rule g861 g10 g860 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg10) (by exact @boundg860) (by decide) (by decide)

def g861p0 : Rule (edge g861) :=
  labelled_rule g861 g49 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1)]).get
    6 2 (by exact @boundg49) (by exact @boundg14) (by decide) (by decide)

def g862 : Edges 6 := [(0,4), (1,0), (1,2), (1,3), (5,4)]

def g862p2 : Rule (edge g862) :=
  labelled_rule g862 g854 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg854) (by exact @boundg10) (by decide) (by decide)

def g862p0 : Rule (edge g862) :=
  labelled_rule g862 g42 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1)]).get
    4 2 (by exact @boundg42) (by exact @boundg14) (by decide) (by decide)

theorem boundg862 : Universal (edge g862) 8 :=
  by_window ([g862p2, g862p0] : List (Rule (edge g862))).get 8 4 0 (by decide) (by decide)

def g861p2 : Rule (edge g861) :=
  labelled_rule g861 g862 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg862) (by exact @boundg10) (by decide) (by decide)

noncomputable def a16roles : Fin 7 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 0 2) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩]).get

noncomputable def a16 : PortOrder.Rule (edge g861) :=
  PortOrder.labelled g861 (PortOrder.four 0 3 0 2) (PortOrder.four 0 3 0 2) (PortOrder.four 0 3 0 5)
    (PortOrder.forests g10 g7 g10 g14) (PortOrder.four_bounds g10 g7 g10 g14 (by exact @boundg10) (by exact @boundg7) (by exact @boundg10) (by exact @boundg14))
    a16roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g861.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g10 g7 g10 g14) p)) (a16roles e.1) (a16roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg861 : Universal (edge g861) 11 :=
  PortOrder.by_crossing ([g861p1, g861p0, g861p2] : List (Rule (edge g861))).get ([a16] : List (PortOrder.Rule (edge g861))).get 11 5 (by decide) (by decide) (by decide)

def g859p5 : Rule (edge g859) :=
  labelled_rule g859 g10 g861 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 11 (by exact @boundg10) (by exact @boundg861) (by decide) (by decide)

theorem boundg859 : Universal (edge g859) 12 :=
  by_window ([g859p1, g859p5] : List (Rule (edge g859))).get 12 0 6 (by decide) (by decide)

noncomputable def a17roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 8 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩]).get

noncomputable def a17 : PortOrder.Rule (edge g799) :=
  PortOrder.labelled g799 (PortOrder.four 1 8 5 1) (PortOrder.four 1 12 7 1) (PortOrder.four 14 12 15 15)
    (PortOrder.forests g2 g859 g4 g2) (PortOrder.four_bounds g2 g859 g4 g2 (by exact @boundg2) (by exact @boundg859) (by exact @boundg4) (by exact @boundg2))
    a17roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g799.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g859 g4 g2) p)) (a17roles e.1) (a17roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case7In : Universal (edge g799) 32 :=
  PortOrder.by_crossing ([g799p8, g799p9, g799p3, g799p1] : List (Rule (edge g799))).get ([a17] : List (PortOrder.Rule (edge g799))).get 32 16 (by decide) (by decide) (by decide)

def g863 : Edges 17 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (7,16), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9), (15,0)]

def g864 : Edges 15 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (7,14), (8,9), (8,10), (8,11), (12,8), (13,0)]

def g865 : Edges 10 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (7,9), (8,0)]

def g865p1 : Rule (edge g865) :=
  labelled_rule g865 g44 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inr (.inl 1)]).get
    7 2 (by exact @boundg44) (by exact @boundg9) (by decide) (by decide)

def g866 : Edges 9 := [(0,1), (1,6), (2,1), (2,3), (2,4), (5,2), (6,8), (7,0)]

def g866p1 : Rule (edge g866) :=
  labelled_rule g866 g26 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inr (.inl 1)]).get
    6 2 (by exact @boundg26) (by exact @boundg9) (by decide) (by decide)

def g867 : Edges 8 := [(0,1), (1,5), (2,1), (2,3), (4,2), (5,7), (6,0)]

def g867p1 : Rule (edge g867) :=
  labelled_rule g867 g29 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inr (.inl 1)]).get
    5 2 (by exact @boundg29) (by exact @boundg9) (by decide) (by decide)

def g868 : Edges 7 := [(0,1), (1,4), (2,1), (3,2), (4,6), (5,0)]

def g868p1 : Rule (edge g868) :=
  labelled_rule g868 g33 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inr (.inl 1)]).get
    4 2 (by exact @boundg33) (by exact @boundg9) (by decide) (by decide)

def g868p4 : Rule (edge g868) :=
  labelled_rule g868 g35 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inr (.inl 0)]).get
    5 1 (by exact @boundg35) (by exact @boundg2) (by decide) (by decide)

def g868p6 : Rule (edge g868) :=
  labelled_rule g868 g31 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ())]).get
    7 0 (by exact @boundg31) (by exact @boundg10) (by decide) (by decide)

theorem boundg868 : Universal (edge g868) 8 :=
  by_window ([g868p1, g868p4, g868p6] : List (Rule (edge g868))).get 8 4 0 (by decide) (by decide)

def g867p3 : Rule (edge g867) :=
  labelled_rule g867 g868 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg868) (by exact @boundg10) (by decide) (by decide)

theorem boundg867 : Universal (edge g867) 10 :=
  by_window ([g867p1, g867p3] : List (Rule (edge g867))).get 10 5 0 (by decide) (by decide)

def g866p3 : Rule (edge g866) :=
  labelled_rule g866 g867 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg867) (by exact @boundg10) (by decide) (by decide)

theorem boundg866 : Universal (edge g866) 12 :=
  by_window ([g866p1, g866p3] : List (Rule (edge g866))).get 12 6 0 (by decide) (by decide)

def g865p3 : Rule (edge g865) :=
  labelled_rule g865 g866 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg866) (by exact @boundg10) (by decide) (by decide)

theorem boundg865 : Universal (edge g865) 14 :=
  by_window ([g865p1, g865p3] : List (Rule (edge g865))).get 14 7 0 (by decide) (by decide)

theorem boundg864 : Universal (edge g864) 17 :=
  combine_pieces g864 g865 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8, .inl 9]).get
    14 7 (by exact @boundg865) (by exact @boundg4) (by decide) (by decide)

def g863p8 : Rule (edge g863) :=
  labelled_rule g863 g864 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 0), .inl 13, .inl 14]).get
    17 1 (by exact @boundg864) (by exact @boundg2) (by decide) (by decide)

def g869 : Edges 15 := [(0,1), (0,6), (1,5), (5,14), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

def g870 : Edges 12 := [(0,1), (0,3), (1,2), (2,11), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

noncomputable def middle212grade : Fin 12 → ℕ := ([0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle212 : PortOrder.Middle (edge g870) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g870) middle212grade 17 7 9 {3}
    [(0,3,false,0), (4,3,false,0), (1,0,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (2,1,true,0), (11,2,true,0), (10,0,false,0), (9,3,true,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g870) (edge g2) middle212grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g871 : Edges 10 := [(0,1), (1,2), (2,9), (3,4), (3,5), (3,6), (7,3), (8,0)]

def g872 : Edges 5 := [(0,1), (1,2), (2,4), (3,0)]

theorem boundg872 : Universal (edge g872) 5 :=
  linear g872 ([1, 2, 3, 0, 4]).get (by decide) (by decide)

theorem boundg871 : Universal (edge g871) 10 :=
  combine_pieces g871 g4 g872 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 5 (by exact @boundg4) (by exact @boundg872) (by decide) (by decide)

def g870p3 : Rule (edge g870) :=
  labelled_rule g870 g871 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    10 1 (by exact @boundg871) (by exact @boundg2) (by decide) (by decide)

def g873 : Edges 10 := [(0,1), (0,3), (1,2), (2,9), (3,7), (8,0)]

def g874 : Edges 7 := [(0,1), (0,3), (1,2), (2,6), (3,4), (5,0)]

def g874p1 : Rule (edge g874) :=
  labelled_rule g874 g11 g9 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inr (.inl 1)]).get
    4 2 (by exact @boundg11) (by exact @boundg9) (by decide) (by decide)

def g874p2 : Rule (edge g874) :=
  labelled_rule g874 g56 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inr (.inl 0)]).get
    5 1 (by exact @boundg56) (by exact @boundg2) (by decide) (by decide)

def g875 : Edges 6 := [(0,1), (0,3), (1,2), (2,5), (4,0)]

def g875p0 : Rule (edge g875) :=
  labelled_rule g875 g2 g574 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg574) (by decide) (by decide)

def g875p1 : Rule (edge g875) :=
  labelled_rule g875 g30 g9 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inr (.inl 1)]).get
    3 2 (by exact @boundg30) (by exact @boundg9) (by decide) (by decide)

theorem boundg875 : Universal (edge g875) 7 :=
  by_window ([g875p0, g875p1] : List (Rule (edge g875))).get 7 1 2 (by decide) (by decide)

def g874p4 : Rule (edge g874) :=
  labelled_rule g874 g875 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    7 0 (by exact @boundg875) (by exact @boundg10) (by decide) (by decide)

theorem boundg874 : Universal (edge g874) 8 :=
  by_window ([g874p1, g874p2, g874p4] : List (Rule (edge g874))).get 8 4 0 (by decide) (by decide)

theorem boundg873 : Universal (edge g873) 10 :=
  combine_pieces g873 g874 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg874) (by exact @boundg7) (by decide) (by decide)

def g870p4 : Rule (edge g870) :=
  labelled_rule g870 g2 g873 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg873) (by decide) (by decide)

def g876 : Edges 11 := [(0,1), (0,3), (1,2), (2,10), (3,8), (4,3), (4,5), (4,6), (7,4), (9,0)]

noncomputable def middle213grade : Fin 11 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle213 : PortOrder.Middle (edge g876) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g876) middle213grade 16 7 8 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (0,3,false,0), (8,3,true,0), (1,0,true,0), (2,1,true,0), (10,2,true,0), (9,0,false,0), (7,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g876) (edge g2) middle213grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g877 : Edges 9 := [(0,1), (1,8), (2,7), (3,2), (3,4), (3,5), (6,3)]

theorem boundg877 : Universal (edge g877) 9 :=
  combine_pieces g877 g79 g181 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 2]).get
    8 3 (by exact @boundg79) (by exact @boundg181) (by decide) (by decide)

def g876p0 : Rule (edge g876) :=
  labelled_rule g876 g2 g877 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8)]).get
    1 9 (by exact @boundg2) (by exact @boundg877) (by decide) (by decide)

def g878 : Edges 9 := [(0,1), (1,2), (2,8), (3,4), (3,5), (6,3), (7,0)]

theorem boundg878 : Universal (edge g878) 9 :=
  combine_pieces g878 g18 g872 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4]).get
    5 5 (by exact @boundg18) (by exact @boundg872) (by decide) (by decide)

def g876p3 : Rule (edge g876) :=
  labelled_rule g876 g878 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    9 1 (by exact @boundg878) (by exact @boundg2) (by decide) (by decide)

def g879 : Edges 10 := [(0,1), (0,3), (1,2), (2,9), (3,7), (4,3), (4,5), (6,4), (8,0)]

noncomputable def middle214grade : Fin 10 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle214 : PortOrder.Middle (edge g879) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g879) middle214grade 14 6 7 {3}
    [(0,3,false,0), (4,3,false,0), (1,0,true,0), (8,0,false,0), (5,4,true,0), (2,1,true,0), (9,2,true,0), (6,4,false,0), (7,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g879) (edge g2) middle214grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g880 : Edges 8 := [(0,1), (1,7), (2,6), (3,2), (3,4), (5,3)]

theorem boundg880 : Universal (edge g880) 8 :=
  combine_pieces g880 g181 g20 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2]).get
    3 5 (by exact @boundg181) (by exact @boundg20) (by decide) (by decide)

def g879p0 : Rule (edge g879) :=
  labelled_rule g879 g2 g880 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg880) (by decide) (by decide)

def g881 : Edges 8 := [(0,1), (1,2), (2,7), (3,4), (5,3), (6,0)]

theorem boundg881 : Universal (edge g881) 8 :=
  combine_pieces g881 g872 g30 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg872) (by exact @boundg30) (by decide) (by decide)

def g879p3 : Rule (edge g879) :=
  labelled_rule g879 g881 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7]).get
    8 1 (by exact @boundg881) (by exact @boundg2) (by decide) (by decide)

def g882 : Edges 9 := [(0,1), (0,3), (1,2), (2,8), (3,6), (4,3), (5,4), (7,0)]

noncomputable def middle215grade : Fin 9 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle215 : PortOrder.Middle (edge g882) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g882) middle215grade 12 5 6 {3}
    [(0,3,false,0), (4,3,false,0), (1,0,true,0), (5,4,false,0), (2,1,true,0), (8,2,true,0), (7,0,false,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g882) (edge g2) middle215grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g883 : Edges 7 := [(0,1), (1,6), (2,5), (3,2), (4,3)]

theorem boundg883 : Universal (edge g883) 7 :=
  combine_pieces g883 g181 g32 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2]).get
    3 4 (by exact @boundg181) (by exact @boundg32) (by decide) (by decide)

def g882p0 : Rule (edge g882) :=
  labelled_rule g882 g2 g883 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg883) (by decide) (by decide)

def g884 : Edges 7 := [(0,1), (1,2), (2,6), (4,3), (5,0)]

theorem boundg884 : Universal (edge g884) 7 :=
  combine_pieces g884 g872 g14 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4]).get
    5 2 (by exact @boundg872) (by exact @boundg14) (by decide) (by decide)

def g882p3 : Rule (edge g882) :=
  labelled_rule g882 g884 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    7 1 (by exact @boundg884) (by exact @boundg2) (by decide) (by decide)

def g885 : Edges 8 := [(0,1), (0,3), (1,2), (2,7), (3,5), (4,3), (6,0)]

def g885p1 : Rule (edge g885) :=
  labelled_rule g885 g34 g9 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1)]).get
    5 2 (by exact @boundg34) (by exact @boundg9) (by decide) (by decide)

def g886 : Edges 7 := [(0,1), (0,3), (1,2), (2,6), (4,3), (5,0)]

def g886p1 : Rule (edge g886) :=
  labelled_rule g886 g110 g9 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inr (.inl 1)]).get
    4 2 (by exact @boundg110) (by exact @boundg9) (by decide) (by decide)

def g887 : Edges 6 := [(0,1), (1,2), (2,5), (4,0)]

theorem boundg887 : Universal (edge g887) 6 :=
  combine_pieces g887 g872 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4]).get
    5 1 (by exact @boundg872) (by exact @boundg2) (by decide) (by decide)

def g886p3 : Rule (edge g886) :=
  labelled_rule g886 g887 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg887) (by exact @boundg10) (by decide) (by decide)

theorem boundg886 : Universal (edge g886) 8 :=
  by_window ([g886p1, g886p3] : List (Rule (edge g886))).get 8 4 0 (by decide) (by decide)

def g885p5 : Rule (edge g885) :=
  labelled_rule g885 g886 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6]).get
    8 0 (by exact @boundg886) (by exact @boundg10) (by decide) (by decide)

theorem boundg885 : Universal (edge g885) 10 :=
  by_window ([g885p1, g885p5] : List (Rule (edge g885))).get 10 5 0 (by decide) (by decide)

def g882p5 : Rule (edge g882) :=
  labelled_rule g882 g10 g885 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg10) (by exact @boundg885) (by decide) (by decide)

def g888 : Edges 8 := [(0,1), (0,3), (1,2), (2,7), (4,3), (5,4), (6,0)]

def g888p1 : Rule (edge g888) :=
  labelled_rule g888 g35 g9 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1)]).get
    5 2 (by exact @boundg35) (by exact @boundg9) (by decide) (by decide)

def g888p3 : Rule (edge g888) :=
  labelled_rule g888 g884 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg884) (by exact @boundg10) (by decide) (by decide)

theorem boundg888 : Universal (edge g888) 10 :=
  by_window ([g888p1, g888p3] : List (Rule (edge g888))).get 10 5 0 (by decide) (by decide)

def g882p6 : Rule (edge g882) :=
  labelled_rule g882 g888 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7]).get
    10 0 (by exact @boundg888) (by exact @boundg10) (by decide) (by decide)

theorem boundg882 : Universal (edge g882) 12 :=
  ScoreSeed.by_scores ([g882p0, g882p3, g882p5, g882p6] : List (Rule (edge g882))).get 12 5 6 (by decide) middle215

def g879p5 : Rule (edge g879) :=
  labelled_rule g879 g882 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg882) (by exact @boundg10) (by decide) (by decide)

def g889 : Edges 9 := [(0,1), (0,3), (1,2), (2,8), (3,6), (4,3), (4,5), (7,0)]

noncomputable def middle216grade : Fin 9 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle216 : PortOrder.Middle (edge g889) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g889) middle216grade 12 5 6 {3}
    [(0,3,false,0), (4,3,false,0), (1,0,true,0), (5,4,true,0), (2,1,true,0), (8,2,true,0), (7,0,false,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g889) (edge g2) middle216grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g890 : Edges 7 := [(0,1), (1,6), (2,5), (3,2), (3,4)]

theorem boundg890 : Universal (edge g890) 7 :=
  combine_pieces g890 g181 g22 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2]).get
    3 4 (by exact @boundg181) (by exact @boundg22) (by decide) (by decide)

def g889p0 : Rule (edge g889) :=
  labelled_rule g889 g2 g890 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg890) (by decide) (by decide)

def g891 : Edges 7 := [(0,1), (1,2), (2,6), (3,4), (5,0)]

theorem boundg891 : Universal (edge g891) 7 :=
  combine_pieces g891 g872 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4]).get
    5 2 (by exact @boundg872) (by exact @boundg9) (by decide) (by decide)

def g889p3 : Rule (edge g889) :=
  labelled_rule g889 g891 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    7 1 (by exact @boundg891) (by exact @boundg2) (by decide) (by decide)

def g892 : Edges 8 := [(0,1), (0,3), (1,2), (2,7), (3,5), (6,0)]

theorem boundg892 : Universal (edge g892) 8 :=
  combine_pieces g892 g874 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg874) (by exact @boundg2) (by decide) (by decide)

def g889p4 : Rule (edge g889) :=
  labelled_rule g889 g10 g892 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg892) (by decide) (by decide)

def g889p5 : Rule (edge g889) :=
  labelled_rule g889 g885 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg885) (by exact @boundg10) (by decide) (by decide)

theorem boundg889 : Universal (edge g889) 12 :=
  ScoreSeed.by_scores ([g889p0, g889p3, g889p4, g889p5] : List (Rule (edge g889))).get 12 5 6 (by decide) middle216

def g879p6 : Rule (edge g879) :=
  labelled_rule g879 g10 g889 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg10) (by exact @boundg889) (by decide) (by decide)

theorem boundg879 : Universal (edge g879) 14 :=
  ScoreSeed.by_scores ([g879p0, g879p3, g879p5, g879p6] : List (Rule (edge g879))).get 14 6 7 (by decide) middle214

def g876p5 : Rule (edge g876) :=
  labelled_rule g876 g879 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg879) (by exact @boundg10) (by decide) (by decide)

def g893 : Edges 10 := [(0,1), (0,3), (1,2), (2,9), (3,7), (4,3), (4,5), (4,6), (8,0)]

noncomputable def middle217grade : Fin 10 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle217 : PortOrder.Middle (edge g893) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g893) middle217grade 14 6 7 {3}
    [(0,3,false,0), (4,3,false,0), (1,0,true,0), (5,4,true,0), (6,4,true,0), (2,1,true,0), (9,2,true,0), (8,0,false,0), (7,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g893) (edge g2) middle217grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
