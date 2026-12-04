import Sumner_PortCases15

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg856 : Universal (edge g856) 15 :=
  by_window ([g856p0, g856p4] : List (Rule (edge g856))).get 15 4 2 (by decide) (by decide)

def g851p4 : Rule (edge g851) :=
  labelled_rule g851 g1 g856 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg1) (by exact @boundg856) (by decide) (by decide)

theorem boundg851 : Universal (edge g851) 16 :=
  by_window ([g851p5, g851p1, g851p4] : List (Rule (edge g851))).get 16 0 8 (by decide) (by decide)

def g849p4 : Rule (edge g849) :=
  labelled_rule g849 g1 g851 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg1) (by exact @boundg851) (by decide) (by decide)

def g860 : Edges 8 := [(0,6), (0,7), (1,0), (1,2), (2,3), (4,1), (5,1)]

def g861 : Edges 5 := [(0,3), (0,4), (1,2)]

theorem boundg861 : Universal (edge g861) 5 :=
  combine_pieces g861 g5 g44 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2]).get
    4 2 (by exact @boundg5) (by exact @boundg44) (by decide) (by decide)

def g860p1 : Rule (edge g860) :=
  labelled_rule g860 g9 g861 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @boundg9) (by exact @boundg861) (by decide) (by decide)

def g860p4 : Rule (edge g860) :=
  labelled_rule g860 g1 g852 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg852) (by decide) (by decide)

theorem boundg860 : Universal (edge g860) 10 :=
  by_window ([g860p1, g860p4] : List (Rule (edge g860))).get 10 0 5 (by decide) (by decide)

def g849p6 : Rule (edge g849) :=
  labelled_rule g849 g2 g860 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @boundg2) (by exact @boundg860) (by decide) (by decide)

theorem boundg849 : Universal (edge g849) 20 :=
  by_window ([g849p1, g849p4, g849p6] : List (Rule (edge g849))).get 20 0 10 (by decide) (by decide)

def g844p3 : Rule (edge g844) :=
  labelled_rule g844 g849 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg849) (by exact @boundg1) (by decide) (by decide)

def g862 : Edges 13 := [(0,11), (0,12), (1,0), (1,2), (2,3), (2,4), (5,1), (6,0), (7,6), (8,6), (9,6), (10,6)]

noncomputable def middle120grade : Fin 13 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle120 : PortOrder.Middle (edge g862) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g862) middle120grade 20 9 10 {0}
    [(11,0,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (10,6,false,0), (3,2,true,0), (4,2,true,0), (5,1,false,0), (12,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g862) (edge g37) middle120grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g863 : Edges 10 := [(0,1), (1,2), (1,3), (4,0), (6,5), (7,5), (8,5), (9,5)]

theorem boundg863 : Universal (edge g863) 11 :=
  combine_pieces g863 g291 g848 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @boundg291) (by exact @boundg848) (by decide) (by decide)

def g862p0 : Rule (edge g862) :=
  labelled_rule g862 g863 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inr (.inl 1)]).get
    11 2 (by exact @boundg863) (by exact @boundg9) (by decide) (by decide)

def g862p1 : Rule (edge g862) :=
  labelled_rule g862 g37 g845 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 12 (by exact @boundg37) (by exact @boundg845) (by decide) (by decide)

def g862p3 : Rule (edge g862) :=
  labelled_rule g862 g851 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg851) (by exact @boundg1) (by decide) (by decide)

def g864 : Edges 12 := [(0,10), (0,11), (1,0), (1,2), (2,3), (2,4), (5,0), (6,5), (7,5), (8,5), (9,5)]

noncomputable def middle121grade : Fin 12 → ℕ := ([9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle121 : PortOrder.Middle (edge g864) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g864) middle121grade 18 8 9 {0}
    [(1,0,false,0), (5,0,false,0), (2,1,true,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (9,5,false,0), (3,2,true,0), (4,2,true,0), (10,0,true,0), (11,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g864) (edge g37) middle121grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g865 : Edges 9 := [(0,1), (1,2), (1,3), (5,4), (6,4), (7,4), (8,4)]

def g866 : Edges 4 := [(0,1), (1,2), (1,3)]

def g866p1 : Rule (edge g866) :=
  labelled_rule g866 g37 g9 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    1 2 (by exact @boundg37) (by exact @boundg9) (by decide) (by decide)

theorem boundg866 : Universal (edge g866) 5 :=
  by_window ([g866p1] : List (Rule (edge g866))).get 5 1 2 (by decide) (by decide)

theorem boundg865 : Universal (edge g865) 10 :=
  combine_pieces g865 g291 g866 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 5 (by exact @boundg291) (by exact @boundg866) (by decide) (by decide)

def g864p0 : Rule (edge g864) :=
  labelled_rule g864 g865 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inr (.inl 1)]).get
    10 2 (by exact @boundg865) (by exact @boundg9) (by decide) (by decide)

def g864p1 : Rule (edge g864) :=
  labelled_rule g864 g1 g845 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg1) (by exact @boundg845) (by decide) (by decide)

def g864p3 : Rule (edge g864) :=
  labelled_rule g864 g856 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg856) (by exact @boundg1) (by decide) (by decide)

def g867 : Edges 7 := [(0,5), (0,6), (1,0), (1,2), (2,3), (2,4)]

def g867p0 : Rule (edge g867) :=
  labelled_rule g867 g866 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1)]).get
    5 2 (by exact @boundg866) (by exact @boundg9) (by decide) (by decide)

def g867p3 : Rule (edge g867) :=
  labelled_rule g867 g858 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg858) (by exact @boundg1) (by decide) (by decide)

theorem boundg867 : Universal (edge g867) 10 :=
  by_window ([g867p0, g867p3] : List (Rule (edge g867))).get 10 5 0 (by decide) (by decide)

def g864p5 : Rule (edge g864) :=
  labelled_rule g864 g2 g867 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5), .inr (.inl 6)]).get
    4 10 (by exact @boundg2) (by exact @boundg867) (by decide) (by decide)

theorem boundg864 : Universal (edge g864) 18 :=
  ScoreSeed.by_scores ([g864p0, g864p1, g864p3, g864p5] : List (Rule (edge g864))).get 18 8 9 (by decide) middle121

def g862p5 : Rule (edge g862) :=
  labelled_rule g862 g1 g864 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg1) (by exact @boundg864) (by decide) (by decide)

def g868 : Edges 8 := [(0,6), (0,7), (1,0), (1,2), (2,3), (2,4), (5,1)]

def g869 : Edges 8 := [(0,1), (1,5), (2,1), (3,2), (4,2), (6,0), (7,0)]

noncomputable def middle122grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle122 : PortOrder.Middle (edge g869) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g869) middle122grade 11 4 5 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,false,0), (7,0,false,0), (3,2,false,0), (4,2,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g869) (edge g37) middle122grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g868p0 : Rule (edge g868) :=
  labelled_rule g868 g848 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1)]).get
    6 2 (by exact @boundg848) (by exact @boundg9) (by decide) (by decide)

def g870 : Edges 6 := [(0,4), (0,5), (1,2), (1,3)]

theorem boundg870 : Universal (edge g870) 7 :=
  combine_pieces g870 g5 g5 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2]).get
    4 4 (by exact @boundg5) (by exact @boundg5) (by decide) (by decide)

def g868p1 : Rule (edge g868) :=
  labelled_rule g868 g37 g870 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 7 (by exact @boundg37) (by exact @boundg870) (by decide) (by decide)

def g868p3 : Rule (edge g868) :=
  labelled_rule g868 g852 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg852) (by exact @boundg1) (by decide) (by decide)

def g868p5 : Rule (edge g868) :=
  labelled_rule g868 g1 g867 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg1) (by exact @boundg867) (by decide) (by decide)

theorem boundg868 : Universal (edge g868) 11 :=
  ScoreSeed.by_scores ([g868p0, g868p1, g868p3, g868p5] : List (Rule (edge g868))).get 11 5 6 (by decide) (PortOrder.turn_middle (D:=edge g868) (E:=edge g869) (by decide) middle122 (by decide))

def g862p6 : Rule (edge g862) :=
  labelled_rule g862 g2 g868 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7)]).get
    4 11 (by exact @boundg2) (by exact @boundg868) (by decide) (by decide)

theorem boundg862 : Universal (edge g862) 20 :=
  ScoreSeed.by_scores ([g862p0, g862p1, g862p3, g862p5, g862p6] : List (Rule (edge g862))).get 20 9 10 (by decide) middle120

def g844p5 : Rule (edge g844) :=
  labelled_rule g844 g1 g862 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg1) (by exact @boundg862) (by decide) (by decide)

theorem boundg844 : Universal (edge g844) 22 :=
  ScoreSeed.by_scores ([g844p1, g844p0, g844p3, g844p5] : List (Rule (edge g844))).get 22 9 11 (by decide) middle119

def g840p3 : Rule (edge g840) :=
  labelled_rule g840 g844 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg844) (by exact @boundg1) (by decide) (by decide)

def g871 : Edges 14 := [(0,12), (0,13), (1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (8,7), (9,7), (10,7), (11,7)]

noncomputable def middle123grade : Fin 14 → ℕ := ([11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle123 : PortOrder.Middle (edge g871) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g871) middle123grade 22 9 11 {0}
    [(12,0,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (11,7,false,0), (6,1,false,0), (13,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g871) (edge g37) middle123grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g872 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (5,0), (7,6), (8,6), (9,6), (10,6)]

def g873 : Edges 6 := [(0,1), (1,2), (1,3), (1,4), (5,0)]

def g873p1 : Rule (edge g873) :=
  labelled_rule g873 g7 g25 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1]).get
    2 3 (by exact @boundg7) (by exact @boundg25) (by decide) (by decide)

def g873p0 : Rule (edge g873) :=
  labelled_rule g873 g37 g77 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 6 (by exact @boundg37) (by exact @boundg77) (by decide) (by decide)

theorem boundg873 : Universal (edge g873) 8 :=
  by_window ([g873p1, g873p0] : List (Rule (edge g873))).get 8 1 3 (by decide) (by decide)

theorem boundg872 : Universal (edge g872) 13 :=
  combine_pieces g872 g291 g873 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 8 (by exact @boundg291) (by exact @boundg873) (by decide) (by decide)

def g871p0 : Rule (edge g871) :=
  labelled_rule g871 g872 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inr (.inl 1)]).get
    13 2 (by exact @boundg872) (by exact @boundg9) (by decide) (by decide)

def g871p1 : Rule (edge g871) :=
  labelled_rule g871 g37 g841 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 14 (by exact @boundg37) (by exact @boundg841) (by decide) (by decide)

def g871p3 : Rule (edge g871) :=
  labelled_rule g871 g862 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg862) (by exact @boundg1) (by decide) (by decide)

def g874 : Edges 9 := [(0,7), (0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (6,1)]

def g874p2 : Rule (edge g874) :=
  labelled_rule g874 g853 g25 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4]).get
    6 3 (by exact @boundg853) (by exact @boundg25) (by decide) (by decide)

def g875 : Edges 8 := [(0,7), (1,0), (1,2), (2,3), (2,4), (2,5), (6,1)]

def g876 : Edges 6 := [(0,5), (1,2), (1,3), (1,4)]

theorem boundg876 : Universal (edge g876) 6 :=
  combine_pieces g876 g77 g44 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1]).get
    6 2 (by exact @boundg77) (by exact @boundg44) (by decide) (by decide)

def g875p1 : Rule (edge g875) :=
  labelled_rule g875 g37 g876 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg37) (by exact @boundg876) (by decide) (by decide)

def g875p2 : Rule (edge g875) :=
  labelled_rule g875 g62 g25 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 3 (by exact @boundg62) (by exact @boundg25) (by decide) (by decide)

theorem boundg875 : Universal (edge g875) 10 :=
  by_window ([g875p1, g875p2] : List (Rule (edge g875))).get 10 1 3 (by decide) (by decide)

def g874p7 : Rule (edge g874) :=
  labelled_rule g874 g875 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7]).get
    10 0 (by exact @boundg875) (by exact @boundg1) (by decide) (by decide)

def g874p0 : Rule (edge g874) :=
  labelled_rule g874 g873 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1)]).get
    8 2 (by exact @boundg873) (by exact @boundg9) (by decide) (by decide)

theorem boundg874 : Universal (edge g874) 12 :=
  by_window ([g874p2, g874p7, g874p0] : List (Rule (edge g874))).get 12 6 0 (by decide) (by decide)

def g871p7 : Rule (edge g871) :=
  labelled_rule g871 g2 g874 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8)]).get
    4 12 (by exact @boundg2) (by exact @boundg874) (by decide) (by decide)

def g877 : Edges 13 := [(0,11), (0,12), (1,0), (1,2), (2,3), (2,4), (2,5), (6,0), (7,6), (8,6), (9,6), (10,6)]

noncomputable def middle124grade : Fin 13 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle124 : PortOrder.Middle (edge g877) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g877) middle124grade 20 8 10 {0}
    [(1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (10,6,false,0), (11,0,true,0), (12,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g877) (edge g37) middle124grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g878 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (9,5)]

theorem boundg878 : Universal (edge g878) 12 :=
  combine_pieces g878 g291 g610 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @boundg291) (by exact @boundg610) (by decide) (by decide)

def g877p0 : Rule (edge g877) :=
  labelled_rule g877 g878 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inr (.inl 1)]).get
    12 2 (by exact @boundg878) (by exact @boundg9) (by decide) (by decide)

def g877p1 : Rule (edge g877) :=
  labelled_rule g877 g1 g841 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg1) (by exact @boundg841) (by decide) (by decide)

def g879 : Edges 8 := [(0,6), (0,7), (1,0), (1,2), (2,3), (2,4), (2,5)]

def g880 : Edges 4 := [(0,2), (0,3), (1,0)]

def g880p0 : Rule (edge g880) :=
  labelled_rule g880 g37 g9 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1)]).get
    1 2 (by exact @boundg37) (by exact @boundg9) (by decide) (by decide)

theorem boundg880 : Universal (edge g880) 5 :=
  by_window ([g880p0] : List (Rule (edge g880))).get 5 1 2 (by decide) (by decide)

def g879p2 : Rule (edge g879) :=
  labelled_rule g879 g880 g25 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    5 3 (by exact @boundg880) (by exact @boundg25) (by decide) (by decide)

def g881 : Edges 7 := [(0,6), (1,0), (1,2), (2,3), (2,4), (2,5)]

def g881p1 : Rule (edge g881) :=
  labelled_rule g881 g1 g876 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg876) (by decide) (by decide)

def g881p2 : Rule (edge g881) :=
  labelled_rule g881 g68 g25 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2]).get
    3 3 (by exact @boundg68) (by exact @boundg25) (by decide) (by decide)

theorem boundg881 : Universal (edge g881) 9 :=
  by_window ([g881p1, g881p2] : List (Rule (edge g881))).get 9 0 3 (by decide) (by decide)

def g879p6 : Rule (edge g879) :=
  labelled_rule g879 g881 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6]).get
    9 0 (by exact @boundg881) (by exact @boundg1) (by decide) (by decide)

def g879p0 : Rule (edge g879) :=
  labelled_rule g879 g610 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1)]).get
    7 2 (by exact @boundg610) (by exact @boundg9) (by decide) (by decide)

theorem boundg879 : Universal (edge g879) 11 :=
  by_window ([g879p2, g879p6, g879p0] : List (Rule (edge g879))).get 11 5 0 (by decide) (by decide)

def g877p6 : Rule (edge g877) :=
  labelled_rule g877 g2 g879 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7)]).get
    4 11 (by exact @boundg2) (by exact @boundg879) (by decide) (by decide)

def g877p3 : Rule (edge g877) :=
  labelled_rule g877 g864 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg864) (by exact @boundg1) (by decide) (by decide)

theorem boundg877 : Universal (edge g877) 20 :=
  ScoreSeed.by_scores ([g877p0, g877p1, g877p6, g877p3] : List (Rule (edge g877))).get 20 8 10 (by decide) middle124

def g871p6 : Rule (edge g871) :=
  labelled_rule g871 g1 g877 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg1) (by exact @boundg877) (by decide) (by decide)

theorem boundg871 : Universal (edge g871) 22 :=
  ScoreSeed.by_scores ([g871p0, g871p1, g871p3, g871p7, g871p6] : List (Rule (edge g871))).get 22 9 11 (by decide) middle123

def g840p6 : Rule (edge g840) :=
  labelled_rule g840 g1 g871 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg1) (by exact @boundg871) (by decide) (by decide)

theorem boundg840 : Universal (edge g840) 24 :=
  ScoreSeed.by_scores ([g840p1, g840p0, g840p3, g840p6] : List (Rule (edge g840))).get 24 9 13 (by decide) middle118

def g835p3 : Rule (edge g835) :=
  labelled_rule g835 g840 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg840) (by exact @boundg1) (by decide) (by decide)

def g882 : Edges 15 := [(0,13), (0,14), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (7,1), (8,0), (9,8), (10,8), (11,8), (12,8)]

noncomputable def middle125grade : Fin 15 → ℕ := ([12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle125 : PortOrder.Middle (edge g882) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g882) middle125grade 24 10 13 {0}
    [(1,0,false,0), (8,0,false,0), (2,1,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (12,8,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (7,1,false,0), (13,0,true,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g882) (edge g37) middle125grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g883 : Edges 12 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,0), (8,7), (9,7), (10,7), (11,7)]

def g884 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,0)]

def g884p1 : Rule (edge g884) :=
  labelled_rule g884 g7 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1]).get
    2 4 (by exact @boundg7) (by exact @boundg2) (by decide) (by decide)

def g884p0 : Rule (edge g884) :=
  labelled_rule g884 g37 g84 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 8 (by exact @boundg37) (by exact @boundg84) (by decide) (by decide)

theorem boundg884 : Universal (edge g884) 10 :=
  by_window ([g884p1, g884p0] : List (Rule (edge g884))).get 10 1 4 (by decide) (by decide)

theorem boundg883 : Universal (edge g883) 15 :=
  combine_pieces g883 g884 g291 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    10 8 (by exact @boundg884) (by exact @boundg291) (by decide) (by decide)

def g882p0 : Rule (edge g882) :=
  labelled_rule g882 g883 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inr (.inl 1)]).get
    15 2 (by exact @boundg883) (by exact @boundg9) (by decide) (by decide)

def g882p1 : Rule (edge g882) :=
  labelled_rule g882 g37 g838 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 16 (by exact @boundg37) (by exact @boundg838) (by decide) (by decide)

def g882p3 : Rule (edge g882) :=
  labelled_rule g882 g871 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg871) (by exact @boundg1) (by decide) (by decide)

def g885 : Edges 10 := [(0,8), (0,9), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (7,1)]

def g885p2 : Rule (edge g885) :=
  labelled_rule g885 g853 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4]).get
    6 4 (by exact @boundg853) (by exact @boundg2) (by decide) (by decide)

def g885p0 : Rule (edge g885) :=
  labelled_rule g885 g884 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1)]).get
    10 2 (by exact @boundg884) (by exact @boundg9) (by decide) (by decide)

def g885p3 : Rule (edge g885) :=
  labelled_rule g885 g874 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg874) (by exact @boundg1) (by decide) (by decide)

theorem boundg885 : Universal (edge g885) 14 :=
  by_window ([g885p2, g885p0, g885p3] : List (Rule (edge g885))).get 14 6 0 (by decide) (by decide)

def g882p8 : Rule (edge g882) :=
  labelled_rule g882 g2 g885 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8), .inr (.inl 9)]).get
    4 14 (by exact @boundg2) (by exact @boundg885) (by decide) (by decide)

def g886 : Edges 10 := [(0,8), (0,9), (1,0), (2,1), (3,0), (4,3), (5,3), (6,3), (7,3)]

def g886p0 : Rule (edge g886) :=
  labelled_rule g886 g817 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1)]).get
    8 2 (by exact @boundg817) (by exact @boundg9) (by decide) (by decide)

def g886p3 : Rule (edge g886) :=
  labelled_rule g886 g2 g853 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4)]).get
    4 6 (by exact @boundg2) (by exact @boundg853) (by decide) (by decide)

theorem boundg886 : Universal (edge g886) 14 :=
  by_window ([g886p0, g886p3] : List (Rule (edge g886))).get 14 4 2 (by decide) (by decide)

def g882p2 : Rule (edge g882) :=
  labelled_rule g882 g886 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg886) (by exact @boundg2) (by decide) (by decide)

def g887 : Edges 14 := [(0,12), (0,13), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (7,0), (8,7), (9,7), (10,7), (11,7)]

noncomputable def middle126grade : Fin 14 → ℕ := ([11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle126 : PortOrder.Middle (edge g887) 23 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g887) middle126grade 23 10 12 {0}
    [(1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (12,0,true,0), (13,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g887) (edge g37) middle126grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g888 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (1,5), (7,6), (8,6), (9,6), (10,6)]

def g889 : Edges 6 := [(0,1), (1,2), (1,3), (1,4), (1,5)]

def g889p1 : Rule (edge g889) :=
  labelled_rule g889 g37 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg37) (by exact @boundg2) (by decide) (by decide)

theorem boundg889 : Universal (edge g889) 9 :=
  by_window ([g889p1] : List (Rule (edge g889))).get 9 1 4 (by decide) (by decide)

theorem boundg888 : Universal (edge g888) 14 :=
  combine_pieces g888 g889 g291 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 8 (by exact @boundg889) (by exact @boundg291) (by decide) (by decide)

def g887p0 : Rule (edge g887) :=
  labelled_rule g887 g888 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inr (.inl 1)]).get
    14 2 (by exact @boundg888) (by exact @boundg9) (by decide) (by decide)

def g887p1 : Rule (edge g887) :=
  labelled_rule g887 g1 g838 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg1) (by exact @boundg838) (by decide) (by decide)

def g890 : Edges 9 := [(0,7), (0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6)]

def g890p2 : Rule (edge g890) :=
  labelled_rule g890 g880 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3]).get
    5 4 (by exact @boundg880) (by exact @boundg2) (by decide) (by decide)

def g890p0 : Rule (edge g890) :=
  labelled_rule g890 g889 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1)]).get
    9 2 (by exact @boundg889) (by exact @boundg9) (by decide) (by decide)

theorem boundg890 : Universal (edge g890) 13 :=
  by_window ([g890p2, g890p0] : List (Rule (edge g890))).get 13 5 2 (by decide) (by decide)

def g887p7 : Rule (edge g887) :=
  labelled_rule g887 g2 g890 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8)]).get
    4 13 (by exact @boundg2) (by exact @boundg890) (by decide) (by decide)

def g887p3 : Rule (edge g887) :=
  labelled_rule g887 g877 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg877) (by exact @boundg1) (by decide) (by decide)

def g891 : Edges 9 := [(0,7), (0,8), (1,0), (2,0), (3,2), (4,2), (5,2), (6,2)]

def g891p2 : Rule (edge g891) :=
  labelled_rule g891 g2 g880 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3)]).get
    4 5 (by exact @boundg2) (by exact @boundg880) (by decide) (by decide)

def g892 : Edges 6 := [(2,1), (3,1), (4,1), (5,1)]

theorem boundg892 : Universal (edge g892) 8 :=
  combine_pieces g892 g291 g37 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 1 (by exact @boundg291) (by exact @boundg37) (by decide) (by decide)

def g891p0 : Rule (edge g891) :=
  labelled_rule g891 g892 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1)]).get
    8 2 (by exact @boundg892) (by exact @boundg9) (by decide) (by decide)

theorem boundg891 : Universal (edge g891) 13 :=
  by_window ([g891p2, g891p0] : List (Rule (edge g891))).get 13 4 2 (by decide) (by decide)

def g887p2 : Rule (edge g887) :=
  labelled_rule g887 g891 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 4 (by exact @boundg891) (by exact @boundg2) (by decide) (by decide)

theorem boundg887 : Universal (edge g887) 23 :=
  ScoreSeed.by_scores ([g887p0, g887p1, g887p7, g887p3, g887p2] : List (Rule (edge g887))).get 23 10 12 (by decide) middle126

def g882p7 : Rule (edge g882) :=
  labelled_rule g882 g1 g887 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 23 (by exact @boundg1) (by exact @boundg887) (by decide) (by decide)

theorem boundg882 : Universal (edge g882) 24 :=
  ScoreSeed.by_scores ([g882p0, g882p1, g882p3, g882p8, g882p2, g882p7] : List (Rule (edge g882))).get 24 10 13 (by decide) middle125

def g835p7 : Rule (edge g835) :=
  labelled_rule g835 g1 g882 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg1) (by exact @boundg882) (by decide) (by decide)

theorem case329254970 : Universal (edge g835) 30 :=
  PortOrder.balanced ([g835p0, g835p1, g835p3, g835p7] : List (Rule (edge g835))).get a74 (by decide) (by decide)

noncomputable def roles329254970 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 5 5 2) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩]).get

noncomputable def record329254970 (body : ∀ p,Universal (edge ((PortOrder.forests g9 g84 g291 g9) p)) ((PortOrder.four 2 8 8 2) p)) : PortOrder.Rule (edge g835) :=
  PortOrder.labelled g835 (PortOrder.four 2 5 5 2) (PortOrder.four 2 8 8 2) (PortOrder.four 12 8 13 14) (PortOrder.forests g9 g84 g291 g9) body roles329254970 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g835.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g84 g291 g9) p)) (roles329254970 e.1) (roles329254970 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry329254970 : PortOrder.Entry where
  id := "c16-329254970"
  tree := g835
  left := 1
  right := 0
  size := (PortOrder.four 2 5 5 2)
  budget := (PortOrder.four 2 8 8 2)
  pieces := (PortOrder.forests g9 g84 g291 g9)
  marked := fun body => PortOrder.on_balanced_arc (record329254970 body) 1 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 12 8 13 14) p ≤ 14; decide)
  universal := by exact @case329254970

def g893 : Edges 16 := [(0,14), (1,0), (1,2), (1,7), (3,2), (4,2), (5,2), (6,2), (8,1), (9,0), (9,10), (9,11), (9,12), (9,13), (15,0)]

def g894 : Edges 6 := [(1,0), (2,0), (3,0), (4,0)]

def g895 : Edges 6 := [(0,1), (0,2), (0,3), (0,4)]

theorem boundg894 : Universal (edge g894) 8 :=
  combine_pieces g894 g291 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    8 1 (by exact @boundg291) (by exact @boundg37) (by decide) (by decide)

theorem boundg895 : Universal (edge g895) 8 :=
  combine_pieces g895 g84 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    8 1 (by exact @boundg84) (by exact @boundg37) (by decide) (by decide)

noncomputable def a75roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 6 6 1) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 6)⟩, .inr ⟨(false,true),(1 : Fin 6)⟩, .inr ⟨(false,true),(2 : Fin 6)⟩, .inr ⟨(false,true),(3 : Fin 6)⟩, .inr ⟨(false,true),(4 : Fin 6)⟩, .inr ⟨(false,true),(5 : Fin 6)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(true,false),(0 : Fin 6)⟩, .inr ⟨(true,false),(1 : Fin 6)⟩, .inr ⟨(true,false),(2 : Fin 6)⟩, .inr ⟨(true,false),(3 : Fin 6)⟩, .inr ⟨(true,false),(4 : Fin 6)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(true,false),(5 : Fin 6)⟩]).get

noncomputable def a75 : PortOrder.Rule (edge g893) :=
  PortOrder.labelled g893 (PortOrder.four 1 6 6 1) (PortOrder.four 1 8 8 1) (PortOrder.four 13 8 14 14)
    (PortOrder.forests g37 g894 g895 g37) (PortOrder.four_bounds g37 g894 g895 g37 (by exact @boundg37) (by exact @boundg894) (by exact @boundg895) (by exact @boundg37))
    a75roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g893.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g894 g895 g37) p)) (a75roles e.1) (a75roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked329255004 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 1=x ∧ f 0=y ∧ ∀ u v,edge g893 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a75 1 0 rfl rfl (by decide) R ht x y xy dx dy

def g896 : Edges 14 := [(0,1), (0,6), (2,1), (3,1), (4,1), (5,1), (7,0), (8,9), (8,10), (8,11), (8,12)]

def g897 : Edges 8 := [(0,1), (0,6), (2,1), (3,1), (4,1), (5,1), (7,0)]

def g898 : Edges 7 := [(0,1), (0,5), (2,1), (3,1), (4,1), (6,0)]

noncomputable def middle127grade : Fin 7 → ℕ := ([5, 0, 0, 0, 0, 0, 0]).get

theorem middle127 : PortOrder.Middle (edge g898) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g898) middle127grade 10 4 5 {0}
    [(1,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (5,0,true,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g898) (edge g37) middle127grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g899 : Edges 6 := [(0,4), (5,0)]

theorem boundg899 : Universal (edge g899) 6 :=
  combine_pieces g899 g49 g25 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2]).get
    3 3 (by exact @boundg49) (by exact @boundg25) (by decide) (by decide)

def g898p1 : Rule (edge g898) :=
  labelled_rule g898 g899 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg899) (by exact @boundg1) (by decide) (by decide)

def g900 : Edges 5 := [(1,0), (2,0), (3,0)]

theorem boundg900 : Universal (edge g900) 6 :=
  combine_pieces g900 g120 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    6 1 (by exact @boundg120) (by exact @boundg37) (by decide) (by decide)

def g898p0 : Rule (edge g898) :=
  labelled_rule g898 g37 g900 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 6 (by exact @boundg37) (by exact @boundg900) (by decide) (by decide)

def g901 : Edges 6 := [(0,1), (0,4), (2,1), (3,1), (5,0)]

def g901p0 : Rule (edge g901) :=
  labelled_rule g901 g37 g554 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg37) (by exact @boundg554) (by decide) (by decide)

def g901p2 : Rule (edge g901) :=
  labelled_rule g901 g1 g314 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg314) (by decide) (by decide)

theorem boundg901 : Universal (edge g901) 8 :=
  by_window ([g901p0, g901p2] : List (Rule (edge g901))).get 8 0 4 (by decide) (by decide)

def g898p2 : Rule (edge g898) :=
  labelled_rule g898 g1 g901 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg1) (by exact @boundg901) (by decide) (by decide)

theorem boundg898 : Universal (edge g898) 10 :=
  ScoreSeed.by_scores ([g898p1, g898p0, g898p2] : List (Rule (edge g898))).get 10 4 5 (by decide) middle127

def g897p2 : Rule (edge g897) :=
  labelled_rule g897 g1 g898 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg1) (by exact @boundg898) (by decide) (by decide)

noncomputable def a76roles : Fin 8 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 1 4 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a76 : PortOrder.Rule (edge g897) :=
  PortOrder.labelled g897 (PortOrder.four 1 1 4 0) (PortOrder.four 1 1 4 0) (PortOrder.four 1 6 5 0)
    (PortOrder.forests g37 g37 g2 g1) (PortOrder.four_bounds g37 g37 g2 g1 (by exact @boundg37) (by exact @boundg37) (by exact @boundg2) (by exact @boundg1))
    a76roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g897.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g37 g2 g1) p)) (a76roles e.1) (a76roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a77roles : Fin 8 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 1 4 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a77 : PortOrder.Rule (edge g897) :=
  PortOrder.labelled g897 (PortOrder.four 1 1 4 0) (PortOrder.four 1 1 4 0) (PortOrder.four 6 1 5 0)
    (PortOrder.forests g37 g37 g2 g1) (PortOrder.four_bounds g37 g37 g2 g1 (by exact @boundg37) (by exact @boundg37) (by exact @boundg2) (by exact @boundg1))
    a77roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g897.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g37 g2 g1) p)) (a77roles e.1) (a77roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg897 : Universal (edge g897) 13 :=
  PortOrder.by_crossing ([g897p2] : List (Rule (edge g897))).get ([a76, a77] : List (PortOrder.Rule (edge g897))).get 13 6 (by decide) (by decide) (by decide)

theorem boundg896 : Universal (edge g896) 16 :=
  combine_pieces g896 g897 g895 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    13 8 (by exact @boundg897) (by exact @boundg895) (by decide) (by decide)

def g893p0 : Rule (edge g893) :=
  labelled_rule g893 g896 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 0), .inl 13]).get
    16 1 (by exact @boundg896) (by exact @boundg37) (by decide) (by decide)

def g902 : Edges 14 := [(0,12), (2,1), (3,1), (4,1), (5,1), (7,0), (7,8), (7,9), (7,10), (7,11), (13,0)]

def g903 : Edges 8 := [(0,6), (1,0), (1,2), (1,3), (1,4), (1,5), (7,0)]

def g904 : Edges 7 := [(0,5), (6,0)]

theorem boundg904 : Universal (edge g904) 7 :=
  combine_pieces g904 g49 g2 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2]).get
    3 4 (by exact @boundg49) (by exact @boundg2) (by decide) (by decide)

def g903p1 : Rule (edge g903) :=
  labelled_rule g903 g1 g904 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg904) (by decide) (by decide)

def g903p0 : Rule (edge g903) :=
  labelled_rule g903 g895 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5]).get
    8 1 (by exact @boundg895) (by exact @boundg37) (by decide) (by decide)

def g905 : Edges 7 := [(0,5), (1,0), (1,2), (1,3), (1,4), (6,0)]

noncomputable def middle128grade : Fin 7 → ℕ := ([0, 5, 0, 0, 0, 0, 0]).get

theorem middle128 : PortOrder.Middle (edge g905) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g905) middle128grade 10 4 5 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,true,0), (6,0,false,0), (4,1,true,0), (5,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g905) (edge g37) middle128grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g905p1 : Rule (edge g905) :=
  labelled_rule g905 g1 g899 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg899) (by decide) (by decide)

def g906 : Edges 5 := [(0,1), (0,2), (0,3)]

theorem boundg906 : Universal (edge g906) 6 :=
  combine_pieces g906 g77 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    6 1 (by exact @boundg77) (by exact @boundg37) (by decide) (by decide)

def g905p0 : Rule (edge g905) :=
  labelled_rule g905 g906 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4]).get
    6 1 (by exact @boundg906) (by exact @boundg37) (by decide) (by decide)

def g907 : Edges 6 := [(0,4), (1,0), (1,2), (1,3), (5,0)]

def g907p0 : Rule (edge g907) :=
  labelled_rule g907 g18 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inl 3]).get
    4 1 (by exact @boundg18) (by exact @boundg37) (by decide) (by decide)

def g907p2 : Rule (edge g907) :=
  labelled_rule g907 g522 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg522) (by exact @boundg1) (by decide) (by decide)

theorem boundg907 : Universal (edge g907) 8 :=
  by_window ([g907p0, g907p2] : List (Rule (edge g907))).get 8 4 0 (by decide) (by decide)

def g905p2 : Rule (edge g905) :=
  labelled_rule g905 g907 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg907) (by exact @boundg1) (by decide) (by decide)

theorem boundg905 : Universal (edge g905) 10 :=
  ScoreSeed.by_scores ([g905p1, g905p0, g905p2] : List (Rule (edge g905))).get 10 4 5 (by decide) middle128

def g903p2 : Rule (edge g903) :=
  labelled_rule g903 g905 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 0 (by exact @boundg905) (by exact @boundg1) (by decide) (by decide)

noncomputable def a78roles : Fin 8 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 1 1) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(true,false),(0 : Fin 1)⟩]).get

noncomputable def a78 : PortOrder.Rule (edge g903) :=
  PortOrder.labelled g903 (PortOrder.four 0 4 1 1) (PortOrder.four 0 4 1 1) (PortOrder.four 0 4 5 6)
    (PortOrder.forests g1 g2 g37 g37) (PortOrder.four_bounds g1 g2 g37 g37 (by exact @boundg1) (by exact @boundg2) (by exact @boundg37) (by exact @boundg37))
    a78roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g903.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g37 g37) p)) (a78roles e.1) (a78roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a79roles : Fin 8 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 1 1) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(true,false),(0 : Fin 1)⟩]).get

noncomputable def a79 : PortOrder.Rule (edge g903) :=
  PortOrder.labelled g903 (PortOrder.four 0 4 1 1) (PortOrder.four 0 4 1 1) (PortOrder.four 0 4 6 5)
    (PortOrder.forests g1 g2 g37 g37) (PortOrder.four_bounds g1 g2 g37 g37 (by exact @boundg1) (by exact @boundg2) (by exact @boundg37) (by exact @boundg37))
    a79roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g903.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g37 g37) p)) (a79roles e.1) (a79roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

theorem boundg903 : Universal (edge g903) 13 :=
  PortOrder.by_crossing ([g903p1, g903p0, g903p2] : List (Rule (edge g903))).get ([a78, a79] : List (PortOrder.Rule (edge g903))).get 13 6 (by decide) (by decide) (by decide)

theorem boundg902 : Universal (edge g902) 16 :=
  combine_pieces g902 g903 g894 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @boundg903) (by exact @boundg894) (by decide) (by decide)

def g893p1 : Rule (edge g893) :=
  labelled_rule g893 g37 g902 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 16 (by exact @boundg37) (by exact @boundg902) (by decide) (by decide)

def g908 : Edges 15 := [(0,13), (1,0), (1,6), (7,1), (8,0), (8,9), (8,10), (8,11), (8,12), (14,0)]

def g909 : Edges 11 := [(0,9), (1,0), (1,2), (3,1), (4,0), (4,5), (4,6), (4,7), (4,8), (10,0)]

noncomputable def middle129grade : Fin 11 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle129 : PortOrder.Middle (edge g909) 17 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g909) middle129grade 17 8 9 {4}
    [(0,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (8,4,true,0), (1,0,false,0), (10,0,false,0), (2,1,true,0), (3,1,false,0), (9,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g909) (edge g37) middle129grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch
