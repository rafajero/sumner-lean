import Sumner_PortCases02

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g152 : Edges 4 := [(1,0), (2,3)]

theorem boundg152 : Universal (edge g152) 4 :=
  combine_pieces g152 g7 g44 ([.inl 0, .inl 1, .inr 0, .inr 1]).get
    2 2 (by exact @boundg7) (by exact @boundg44) (by decide) (by decide)

def g151p0 : Rule (edge g151) :=
  labelled_rule g151 g37 g152 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg37) (by exact @boundg152) (by decide) (by decide)

def g151p1 : Rule (edge g151) :=
  labelled_rule g151 g150 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg150) (by exact @boundg1) (by decide) (by decide)

def g151p2 : Rule (edge g151) :=
  labelled_rule g151 g1 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg45) (by decide) (by decide)

def g153 : Edges 4 := [(0,1), (2,1), (3,0)]

def g153p0 : Rule (edge g153) :=
  labelled_rule g153 g37 g7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0]).get
    1 2 (by exact @boundg37) (by exact @boundg7) (by decide) (by decide)

def g153p2 : Rule (edge g153) :=
  labelled_rule g153 g1 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2)]).get
    0 3 (by exact @boundg1) (by exact @boundg49) (by decide) (by decide)

theorem boundg153 : Universal (edge g153) 4 :=
  by_window ([g153p0, g153p2] : List (Rule (edge g153))).get 4 0 2 (by decide) (by decide)

def g151p3 : Rule (edge g151) :=
  labelled_rule g151 g153 g37 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3]).get
    4 1 (by exact @boundg153) (by exact @boundg37) (by decide) (by decide)

theorem boundg151 : Universal (edge g151) 7 :=
  ScoreSeed.by_scores ([g151p0, g151p1, g151p2, g151p3] : List (Rule (edge g151))).get 7 3 3 (by decide) middle24

def g148p3 : Rule (edge g148) :=
  labelled_rule g148 g151 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg151) (by exact @boundg1) (by decide) (by decide)

theorem boundg148 : Universal (edge g148) 8 :=
  ScoreSeed.by_scores ([g148p0, g148p1, g148p2, g148p3] : List (Rule (edge g148))).get 8 3 4 (by decide) middle23

def g144p3 : Rule (edge g144) :=
  labelled_rule g144 g148 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg148) (by exact @boundg1) (by decide) (by decide)

theorem boundg144 : Universal (edge g144) 10 :=
  ScoreSeed.by_scores ([g144p0, g144p1, g144p2, g144p3] : List (Rule (edge g144))).get 10 4 5 (by decide) middle22

def g140p3 : Rule (edge g140) :=
  labelled_rule g140 g144 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg144) (by exact @boundg1) (by decide) (by decide)

theorem boundg140 : Universal (edge g140) 12 :=
  ScoreSeed.by_scores ([g140p0, g140p1, g140p2, g140p3] : List (Rule (edge g140))).get 12 5 6 (by decide) middle21

theorem boundg139 : Universal (edge g139) 12 :=
  combine_pieces g139 g140 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7, .inl 8]).get
    12 1 (by exact @boundg140) (by exact @boundg37) (by decide) (by decide)

def g136p7 : Rule (edge g136) :=
  labelled_rule g136 g25 g139 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9)]).get
    3 12 (by exact @boundg25) (by exact @boundg139) (by decide) (by decide)

def g154 : Edges 13 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (8,6), (9,6), (10,6), (12,0)]

noncomputable def middle25grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0]).get

theorem middle25 : PortOrder.Middle (edge g154) 19 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g154) middle25grade 19 7 9 {6}
    [(5,6,true,0), (8,6,false,0), (9,6,false,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (11,5,true,0), (4,1,true,0), (10,6,false,0), (12,0,false,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g154) (edge g37) middle25grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g155 : Edges 11 := [(0,3), (1,0), (1,2), (4,10), (5,4), (5,6), (7,5), (8,5), (9,5)]

theorem boundg155 : Universal (edge g155) 11 :=
  combine_pieces g155 g114 g67 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 4 (by exact @boundg114) (by exact @boundg67) (by decide) (by decide)

def g154p0 : Rule (edge g154) :=
  labelled_rule g154 g37 g155 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 11 (by exact @boundg37) (by exact @boundg155) (by decide) (by decide)

def g156 : Edges 11 := [(0,3), (1,2), (3,9), (4,3), (4,5), (6,4), (7,4), (8,4), (10,0)]

theorem boundg156 : Universal (edge g156) 12 :=
  combine_pieces g156 g135 g44 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg135) (by exact @boundg44) (by decide) (by decide)

def g154p1 : Rule (edge g154) :=
  labelled_rule g154 g156 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg156) (by exact @boundg37) (by decide) (by decide)

def g157 : Edges 12 := [(0,1), (0,4), (1,3), (4,10), (5,4), (5,6), (7,5), (8,5), (9,5), (11,0)]

theorem boundg157 : Universal (edge g157) 14 :=
  combine_pieces g157 g122 g37 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 1 (by exact @boundg122) (by exact @boundg37) (by decide) (by decide)

def g154p2 : Rule (edge g154) :=
  labelled_rule g154 g1 g157 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg1) (by exact @boundg157) (by decide) (by decide)

def g158 : Edges 12 := [(0,1), (0,4), (1,3), (2,1), (4,10), (5,4), (5,6), (7,5), (8,5), (9,5), (11,0)]

def g159 : Edges 10 := [(0,2), (1,0), (3,9), (4,3), (4,5), (6,4), (7,4), (8,4)]

theorem boundg159 : Universal (edge g159) 10 :=
  combine_pieces g159 g114 g68 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg114) (by exact @boundg68) (by decide) (by decide)

def g158p0 : Rule (edge g158) :=
  labelled_rule g158 g37 g159 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg37) (by exact @boundg159) (by decide) (by decide)

def g160 : Edges 8 := [(0,1), (0,4), (1,3), (2,1), (4,6), (7,0)]

theorem boundg160 : Universal (edge g160) 8 :=
  combine_pieces g160 g148 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inl 6]).get
    8 1 (by exact @boundg148) (by exact @boundg37) (by decide) (by decide)

def g158p5 : Rule (edge g158) :=
  labelled_rule g158 g25 g160 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @boundg25) (by exact @boundg160) (by decide) (by decide)

def g158p2 : Rule (edge g158) :=
  labelled_rule g158 g1 g122 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg1) (by exact @boundg122) (by decide) (by decide)

theorem boundg158 : Universal (edge g158) 16 :=
  by_window ([g158p0, g158p5, g158p2] : List (Rule (edge g158))).get 16 0 8 (by decide) (by decide)

def g154p3 : Rule (edge g154) :=
  labelled_rule g154 g158 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg158) (by exact @boundg1) (by decide) (by decide)

def g161 : Edges 9 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,7), (8,0)]

theorem boundg161 : Universal (edge g161) 10 :=
  combine_pieces g161 g144 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inl 6, .inl 7]).get
    10 1 (by exact @boundg144) (by exact @boundg37) (by decide) (by decide)

def g154p6 : Rule (edge g154) :=
  labelled_rule g154 g25 g161 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8)]).get
    3 10 (by exact @boundg25) (by exact @boundg161) (by decide) (by decide)

theorem boundg154 : Universal (edge g154) 19 :=
  ScoreSeed.by_scores ([g154p0, g154p1, g154p2, g154p3, g154p6] : List (Rule (edge g154))).get 19 7 9 (by decide) middle25

def g136p3 : Rule (edge g136) :=
  labelled_rule g136 g154 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg154) (by exact @boundg1) (by decide) (by decide)

theorem boundg136 : Universal (edge g136) 22 :=
  ScoreSeed.by_scores ([g136p1, g136p2, g136p7, g136p3] : List (Rule (edge g136))).get 22 9 11 (by decide) middle20

def g131p3 : Rule (edge g131) :=
  labelled_rule g131 g136 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg136) (by exact @boundg1) (by decide) (by decide)

theorem boundg131 : Universal (edge g131) 24 :=
  ScoreSeed.by_scores ([g131p2, g131p1, g131p3] : List (Rule (edge g131))).get 24 9 13 (by decide) (PortOrder.turn_middle (D:=edge g131) (E:=edge g132) (by decide) middle19 (by decide))

def g113p3 : Rule (edge g113) :=
  labelled_rule g113 g131 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg131) (by exact @boundg1) (by decide) (by decide)

theorem case028385212 : Universal (edge g113) 30 :=
  PortOrder.balanced ([g113p2, g113p8, g113p3] : List (Rule (edge g113))).get a6 (by decide) (by decide)

noncomputable def roles028385212 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 7 5 1) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def record028385212 (body : ∀ p,Universal (edge ((PortOrder.forests g37 g114 g84 g37) p)) ((PortOrder.four 1 9 8 1) p)) : PortOrder.Rule (edge g113) :=
  PortOrder.labelled g113 (PortOrder.four 1 7 5 1) (PortOrder.four 1 9 8 1) (PortOrder.four 13 14 8 14) (PortOrder.forests g37 g114 g84 g37) body roles028385212 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g113.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g114 g84 g37) p)) (roles028385212 e.1) (roles028385212 e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry028385212 : PortOrder.Entry where
  id := "c16-028385212"
  tree := g113
  left := 0
  right := 1
  size := (PortOrder.four 1 7 5 1)
  budget := (PortOrder.four 1 9 8 1)
  pieces := (PortOrder.forests g37 g114 g84 g37)
  marked := fun body => PortOrder.on_balanced_arc (record028385212 body) 0 1 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 13 14 8 14) p ≤ 14; decide)
  universal := by exact @case028385212

def g162 : Edges 16 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9), (15,0)]

theorem case028385219 : Universal (edge g162) 30 :=
  by exact @PortPilot.pilot

noncomputable def roles028385219 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 7 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def record028385219 (body : ∀ p,Universal (edge ((PortOrder.forests g37 g83 g39 g37) p)) ((PortOrder.four 1 9 7 1) p)) : PortOrder.Rule (edge g162) :=
  PortOrder.labelled g162 (PortOrder.four 1 7 5 1) (PortOrder.four 1 9 7 1) (PortOrder.four 13 9 14 14) (PortOrder.forests g37 g83 g39 g37) body roles028385219 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g162.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g83 g39 g37) p)) (roles028385219 e.1) (roles028385219 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry028385219 : PortOrder.Entry where
  id := "c16-028385219"
  tree := g162
  left := 0
  right := 8
  size := (PortOrder.four 1 7 5 1)
  budget := (PortOrder.four 1 9 7 1)
  pieces := (PortOrder.forests g37 g83 g39 g37)
  marked := fun body => PortOrder.on_balanced_arc (record028385219 body) 0 8 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 13 9 14 14) p ≤ 14; decide)
  universal := by exact @case028385219

def g163 : Edges 16 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,14), (9,8), (9,10), (9,11), (12,9), (13,9), (15,0)]

def g164 : Edges 5 := [(0,4)]

theorem boundg164 : Universal (edge g164) 5 :=
  combine_pieces g164 g44 g25 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1]).get
    2 3 (by exact @boundg44) (by exact @boundg25) (by decide) (by decide)

def g83p1 : Rule (edge g83) :=
  labelled_rule g83 g37 g164 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg37) (by exact @boundg164) (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 11 :=
  by_window ([g83p1] : List (Rule (edge g83))).get 11 1 5 (by decide) (by decide)

noncomputable def a7roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 7 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g163) :=
  PortOrder.labelled g163 (PortOrder.four 1 7 5 1) (PortOrder.four 1 11 7 1) (PortOrder.four 13 11 14 14)
    (PortOrder.forests g37 g83 g90 g37) (PortOrder.four_bounds g37 g83 g90 g37 (by exact @boundg37) (by exact @boundg83) (by exact @boundg90) (by exact @boundg37))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g163.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g83 g90 g37) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked028385220 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 8=y ∧ ∀ u v,edge g163 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a7 0 8 rfl rfl (by decide) R ht x y xy dx dy

def g165 : Edges 14 := [(0,6), (1,2), (1,3), (1,4), (5,1), (6,12), (7,6), (7,8), (7,9), (10,7), (11,7), (13,0)]

theorem boundg165 : Universal (edge g165) 16 :=
  combine_pieces g165 g101 g39 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 7 (by exact @boundg101) (by exact @boundg39) (by decide) (by decide)

def g163p1 : Rule (edge g163) :=
  labelled_rule g163 g165 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg165) (by exact @boundg37) (by decide) (by decide)

def g166 : Edges 14 := [(0,1), (0,6), (1,5), (6,12), (7,6), (7,8), (7,9), (10,7), (11,7), (13,0)]

theorem boundg166 : Universal (edge g166) 14 :=
  combine_pieces g166 g87 g25 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 3 (by exact @boundg87) (by exact @boundg25) (by decide) (by decide)

def g163p2 : Rule (edge g163) :=
  labelled_rule g163 g37 g166 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 14 (by exact @boundg37) (by exact @boundg166) (by decide) (by decide)

def g167 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,13), (8,7), (8,9), (8,10), (11,8), (12,8), (14,0)]

def g168 : Edges 15 := [(0,14), (1,0), (1,2), (2,5), (3,2), (4,2), (6,1), (7,0), (7,8), (8,11), (8,12), (9,8), (10,8), (13,7)]

noncomputable def middle26grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0]).get

theorem middle26 : PortOrder.Middle (edge g168) 23 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g168) middle26grade 23 9 13 {8}
    [(7,8,false,0), (9,8,false,0), (10,8,false,0), (0,7,true,0), (13,7,false,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (14,0,true,0), (6,1,false,0), (5,2,true,0), (11,8,true,0), (12,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g168) (edge g37) middle26grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g169 : Edges 13 := [(0,5), (1,2), (1,3), (4,1), (5,11), (6,5), (6,7), (6,8), (9,6), (10,6), (12,0)]

theorem boundg169 : Universal (edge g169) 14 :=
  combine_pieces g169 g101 g56 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 5 (by exact @boundg101) (by exact @boundg56) (by decide) (by decide)

def g167p1 : Rule (edge g167) :=
  labelled_rule g167 g169 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 1 (by exact @boundg169) (by exact @boundg37) (by decide) (by decide)

def g170 : Edges 13 := [(0,1), (0,5), (1,4), (5,11), (6,5), (6,7), (6,8), (9,6), (10,6), (12,0)]

theorem boundg170 : Universal (edge g170) 14 :=
  combine_pieces g170 g87 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 2 (by exact @boundg87) (by exact @boundg9) (by decide) (by decide)

def g167p2 : Rule (edge g167) :=
  labelled_rule g167 g37 g170 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg37) (by exact @boundg170) (by decide) (by decide)

def g171 : Edges 14 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,12), (7,6), (7,8), (7,9), (10,7), (11,7), (13,0)]

def g172 : Edges 14 := [(0,13), (1,0), (1,2), (2,4), (3,2), (5,1), (6,0), (6,7), (7,10), (7,11), (8,7), (9,7), (12,6)]

noncomputable def middle27grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0]).get

theorem middle27 : PortOrder.Middle (edge g172) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g172) middle27grade 21 9 11 {7}
    [(6,7,false,0), (8,7,false,0), (9,7,false,0), (0,6,true,0), (12,6,false,0), (13,0,true,0), (1,0,false,0), (2,1,true,0), (4,2,true,0), (3,2,false,0), (5,1,false,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g172) (edge g37) middle27grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g173 : Edges 12 := [(0,4), (1,0), (1,2), (3,1), (5,11), (6,5), (6,7), (6,8), (9,6), (10,6)]

theorem boundg173 : Universal (edge g173) 12 :=
  combine_pieces g173 g93 g59 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 5 (by exact @boundg93) (by exact @boundg59) (by decide) (by decide)

def g171p0 : Rule (edge g171) :=
  labelled_rule g171 g37 g173 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0]).get
    1 12 (by exact @boundg37) (by exact @boundg173) (by decide) (by decide)

def g174 : Edges 12 := [(0,4), (1,2), (3,1), (4,10), (5,4), (5,6), (5,7), (8,5), (9,5), (11,0)]

theorem boundg174 : Universal (edge g174) 12 :=
  combine_pieces g174 g101 g49 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg101) (by exact @boundg49) (by decide) (by decide)

def g171p1 : Rule (edge g171) :=
  labelled_rule g171 g174 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 1 (by exact @boundg174) (by exact @boundg37) (by decide) (by decide)

def g175 : Edges 13 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,11), (6,5), (6,7), (6,8), (9,6), (10,6), (12,0)]

def g176 : Edges 13 := [(0,12), (1,0), (1,2), (2,3), (4,1), (5,0), (5,6), (6,9), (6,10), (7,6), (8,6), (11,5)]

noncomputable def middle28grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0]).get

theorem middle28 : PortOrder.Middle (edge g176) 18 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g176) middle28grade 18 8 11 {6}
    [(5,6,false,0), (7,6,false,0), (8,6,false,0), (0,5,true,0), (11,5,false,0), (1,0,false,0), (2,1,true,0), (4,1,false,0), (3,2,true,0), (12,0,true,0), (9,6,true,0), (10,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g176) (edge g37) middle28grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 11 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g177 : Edges 11 := [(0,3), (1,0), (2,1), (4,10), (5,4), (5,6), (5,7), (8,5), (9,5)]

theorem boundg177 : Universal (edge g177) 11 :=
  combine_pieces g177 g93 g62 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 4 (by exact @boundg93) (by exact @boundg62) (by decide) (by decide)

def g175p0 : Rule (edge g175) :=
  labelled_rule g175 g37 g177 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 11 (by exact @boundg37) (by exact @boundg177) (by decide) (by decide)

def g178 : Edges 11 := [(0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (7,4), (8,4), (10,0)]

theorem boundg178 : Universal (edge g178) 12 :=
  combine_pieces g178 g101 g7 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg101) (by exact @boundg7) (by decide) (by decide)

def g175p1 : Rule (edge g175) :=
  labelled_rule g175 g178 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg178) (by exact @boundg37) (by decide) (by decide)

def g179 : Edges 12 := [(0,1), (0,4), (1,3), (2,1), (4,10), (5,4), (5,6), (5,7), (8,5), (9,5), (11,0)]

def g180 : Edges 12 := [(0,11), (1,0), (1,2), (3,1), (4,0), (4,5), (5,8), (5,9), (6,5), (7,5), (10,4)]

noncomputable def middle29grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle29 : PortOrder.Middle (edge g180) 16 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g180) middle29grade 16 7 9 {5}
    [(4,5,false,0), (6,5,false,0), (7,5,false,0), (0,4,true,0), (10,4,false,0), (1,0,false,0), (2,1,true,0), (3,1,false,0), (11,0,true,0), (8,5,true,0), (9,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g180) (edge g37) middle29grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g181 : Edges 10 := [(0,2), (1,0), (3,9), (4,3), (4,5), (4,6), (7,4), (8,4)]

theorem boundg181 : Universal (edge g181) 10 :=
  combine_pieces g181 g93 g68 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @boundg93) (by exact @boundg68) (by decide) (by decide)

def g179p0 : Rule (edge g179) :=
  labelled_rule g179 g37 g181 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg37) (by exact @boundg181) (by decide) (by decide)

def g182 : Edges 10 := [(0,1), (1,3), (2,1), (4,5), (4,6), (7,4), (8,4), (9,0)]

theorem boundg182 : Universal (edge g182) 10 :=
  combine_pieces g182 g90 g64 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4]).get
    7 5 (by exact @boundg90) (by exact @boundg64) (by decide) (by decide)

def g179p4 : Rule (edge g179) :=
  labelled_rule g179 g182 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9]).get
    10 1 (by exact @boundg182) (by exact @boundg37) (by decide) (by decide)

def g179p2 : Rule (edge g179) :=
  labelled_rule g179 g1 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg1) (by exact @boundg87) (by decide) (by decide)

def g183 : Edges 11 := [(0,1), (0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (7,4), (8,4), (10,0)]

def g184 : Edges 11 := [(0,10), (1,0), (1,2), (3,0), (3,4), (4,7), (4,8), (5,4), (6,4), (9,3)]

noncomputable def middle30grade : Fin 11 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle30 : PortOrder.Middle (edge g184) 14 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g184) middle30grade 14 6 8 {4}
    [(3,4,false,0), (5,4,false,0), (6,4,false,0), (0,3,true,0), (1,0,false,0), (2,1,true,0), (9,3,false,0), (10,0,true,0), (7,4,true,0), (8,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g184) (edge g37) middle30grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g185 : Edges 9 := [(0,1), (2,1), (3,4), (3,5), (6,3), (7,3), (8,0)]

theorem boundg185 : Universal (edge g185) 9 :=
  combine_pieces g185 g90 g153 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    7 4 (by exact @boundg90) (by exact @boundg153) (by decide) (by decide)

def g183p3 : Rule (edge g183) :=
  labelled_rule g183 g185 g37 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8]).get
    9 1 (by exact @boundg185) (by exact @boundg37) (by decide) (by decide)

def g186 : Edges 8 := [(0,1), (0,3), (2,1), (3,6), (7,0)]

theorem boundg186 : Universal (edge g186) 8 :=
  combine_pieces g186 g151 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5]).get
    7 2 (by exact @boundg151) (by exact @boundg9) (by decide) (by decide)

def g183p4 : Rule (edge g183) :=
  labelled_rule g183 g9 g186 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inr (.inl 6), .inr (.inl 7)]).get
    2 8 (by exact @boundg9) (by exact @boundg186) (by decide) (by decide)

def g187 : Edges 9 := [(1,0), (2,8), (3,2), (3,4), (3,5), (6,3), (7,3)]

theorem boundg187 : Universal (edge g187) 10 :=
  combine_pieces g187 g93 g7 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 2 (by exact @boundg93) (by exact @boundg7) (by decide) (by decide)

def g183p0 : Rule (edge g183) :=
  labelled_rule g183 g37 g187 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 10 (by exact @boundg37) (by exact @boundg187) (by decide) (by decide)

def g188 : Edges 10 := [(0,2), (2,8), (3,2), (3,4), (3,5), (6,3), (7,3), (9,0)]

theorem boundg188 : Universal (edge g188) 12 :=
  combine_pieces g188 g101 g37 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 1 (by exact @boundg101) (by exact @boundg37) (by decide) (by decide)

def g183p1 : Rule (edge g183) :=
  labelled_rule g183 g188 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg188) (by exact @boundg1) (by decide) (by decide)

def g183p2 : Rule (edge g183) :=
  labelled_rule g183 g1 g97 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg1) (by exact @boundg97) (by decide) (by decide)

theorem boundg183 : Universal (edge g183) 14 :=
  ScoreSeed.by_scores ([g183p3, g183p4, g183p0, g183p1, g183p2] : List (Rule (edge g183))).get 14 5 7 (by decide) (PortOrder.turn_middle (D:=edge g183) (E:=edge g184) (by decide) middle30 (by decide))

def g179p3 : Rule (edge g179) :=
  labelled_rule g179 g183 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg183) (by exact @boundg1) (by decide) (by decide)

def g189 : Edges 9 := [(0,1), (0,4), (1,3), (2,1), (4,7), (8,0)]

theorem boundg189 : Universal (edge g189) 9 :=
  combine_pieces g189 g148 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6]).get
    8 2 (by exact @boundg148) (by exact @boundg9) (by decide) (by decide)

def g179p5 : Rule (edge g179) :=
  labelled_rule g179 g9 g189 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inr (.inl 7), .inr (.inl 8)]).get
    2 9 (by exact @boundg9) (by exact @boundg189) (by decide) (by decide)

theorem boundg179 : Universal (edge g179) 16 :=
  ScoreSeed.by_scores ([g179p0, g179p4, g179p2, g179p3, g179p5] : List (Rule (edge g179))).get 16 6 8 (by decide) (PortOrder.turn_middle (D:=edge g179) (E:=edge g180) (by decide) middle29 (by decide))

def g175p3 : Rule (edge g175) :=
  labelled_rule g175 g1 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg1) (by exact @boundg179) (by decide) (by decide)

def g190 : Edges 12 := [(0,1), (0,4), (2,1), (3,2), (4,10), (5,4), (5,6), (5,7), (8,5), (9,5), (11,0)]

def g191 : Edges 12 := [(0,11), (1,0), (1,2), (2,3), (4,0), (4,5), (5,8), (5,9), (6,5), (7,5), (10,4)]

noncomputable def middle31grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle31 : PortOrder.Middle (edge g191) 16 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g191) middle31grade 16 7 9 {5}
    [(4,5,false,0), (6,5,false,0), (7,5,false,0), (0,4,true,0), (10,4,false,0), (1,0,false,0), (2,1,true,0), (3,2,true,0), (11,0,true,0), (8,5,true,0), (9,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g191) (edge g37) middle31grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g192 : Edges 10 := [(1,0), (2,1), (3,9), (4,3), (4,5), (4,6), (7,4), (8,4)]

def g193 : Edges 3 := [(1,0), (2,1)]

theorem boundg193 : Universal (edge g193) 3 :=
  linear g193 ([2, 1, 0]).get (by decide) (by decide)

theorem boundg192 : Universal (edge g192) 10 :=
  combine_pieces g192 g93 g193 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @boundg93) (by exact @boundg193) (by decide) (by decide)

def g190p0 : Rule (edge g190) :=
  labelled_rule g190 g37 g192 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg37) (by exact @boundg192) (by decide) (by decide)

def g194 : Edges 10 := [(0,1), (2,1), (3,2), (4,5), (4,6), (7,4), (8,4), (9,0)]

theorem boundg194 : Universal (edge g194) 10 :=
  combine_pieces g194 g90 g65 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4]).get
    7 5 (by exact @boundg90) (by exact @boundg65) (by decide) (by decide)

def g190p4 : Rule (edge g190) :=
  labelled_rule g190 g194 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9]).get
    10 1 (by exact @boundg194) (by exact @boundg37) (by decide) (by decide)

def g190p1 : Rule (edge g190) :=
  labelled_rule g190 g178 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg178) (by exact @boundg1) (by decide) (by decide)

def g190p3 : Rule (edge g190) :=
  labelled_rule g190 g1 g183 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg1) (by exact @boundg183) (by decide) (by decide)

def g195 : Edges 9 := [(0,1), (0,4), (2,1), (3,2), (4,7), (8,0)]

def g196 : Edges 7 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0)]

noncomputable def middle32grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle32 : PortOrder.Middle (edge g196) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g196) middle32grade 9 4 4 {0}
    [(1,0,true,0), (4,0,true,0), (2,1,false,0), (5,4,true,0), (3,2,false,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g196) (edge g37) middle32grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g197 : Edges 5 := [(1,0), (2,1), (3,4)]

theorem boundg197 : Universal (edge g197) 5 :=
  combine_pieces g197 g193 g44 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1]).get
    3 2 (by exact @boundg193) (by exact @boundg44) (by decide) (by decide)

def g196p0 : Rule (edge g196) :=
  labelled_rule g196 g37 g197 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg37) (by exact @boundg197) (by decide) (by decide)

def g198 : Edges 6 := [(0,3), (2,1), (3,4), (5,0)]

theorem boundg198 : Universal (edge g198) 6 :=
  combine_pieces g198 g40 g7 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg40) (by exact @boundg7) (by decide) (by decide)

def g196p1 : Rule (edge g196) :=
  labelled_rule g196 g198 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg198) (by exact @boundg1) (by decide) (by decide)

def g196p3 : Rule (edge g196) :=
  labelled_rule g196 g1 g151 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg1) (by exact @boundg151) (by decide) (by decide)

def g196p4 : Rule (edge g196) :=
  labelled_rule g196 g65 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inl 4]).get
    5 1 (by exact @boundg65) (by exact @boundg37) (by decide) (by decide)

theorem boundg196 : Universal (edge g196) 9 :=
  ScoreSeed.by_scores ([g196p0, g196p1, g196p3, g196p4] : List (Rule (edge g196))).get 9 4 4 (by decide) middle32

theorem boundg195 : Universal (edge g195) 9 :=
  combine_pieces g195 g196 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6]).get
    9 2 (by exact @boundg196) (by exact @boundg9) (by decide) (by decide)

def g190p5 : Rule (edge g190) :=
  labelled_rule g190 g9 g195 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inr (.inl 7), .inr (.inl 8)]).get
    2 9 (by exact @boundg9) (by exact @boundg195) (by decide) (by decide)

theorem boundg190 : Universal (edge g190) 16 :=
  ScoreSeed.by_scores ([g190p0, g190p4, g190p1, g190p3, g190p5] : List (Rule (edge g190))).get 16 6 8 (by decide) (PortOrder.turn_middle (D:=edge g190) (E:=edge g191) (by decide) middle31 (by decide))

def g175p4 : Rule (edge g175) :=
  labelled_rule g175 g190 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg190) (by exact @boundg1) (by decide) (by decide)

def g199 : Edges 10 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,8), (9,0)]

def g200 : Edges 8 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,6), (7,0)]

noncomputable def middle33grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle33 : PortOrder.Middle (edge g200) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g200) middle33grade 10 4 5 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (3,2,false,0), (6,5,true,0), (7,0,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g200) (edge g37) middle33grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g201 : Edges 6 := [(0,3), (1,0), (2,1), (4,5)]

theorem boundg201 : Universal (edge g201) 6 :=
  combine_pieces g201 g62 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1]).get
    4 2 (by exact @boundg62) (by exact @boundg44) (by decide) (by decide)

def g200p0 : Rule (edge g200) :=
  labelled_rule g200 g37 g201 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg37) (by exact @boundg201) (by decide) (by decide)

def g200p1 : Rule (edge g200) :=
  labelled_rule g200 g198 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg198) (by exact @boundg37) (by decide) (by decide)

def g200p3 : Rule (edge g200) :=
  labelled_rule g200 g1 g148 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg148) (by decide) (by decide)

def g200p4 : Rule (edge g200) :=
  labelled_rule g200 g196 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg196) (by exact @boundg1) (by decide) (by decide)

theorem boundg200 : Universal (edge g200) 10 :=
  ScoreSeed.by_scores ([g200p0, g200p1, g200p3, g200p4] : List (Rule (edge g200))).get 10 4 5 (by decide) middle33

theorem boundg199 : Universal (edge g199) 10 :=
  combine_pieces g199 g200 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7]).get
    10 2 (by exact @boundg200) (by exact @boundg9) (by decide) (by decide)

def g175p6 : Rule (edge g175) :=
  labelled_rule g175 g9 g199 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inr (.inl 8), .inr (.inl 9)]).get
    2 10 (by exact @boundg9) (by exact @boundg199) (by decide) (by decide)

theorem boundg175 : Universal (edge g175) 18 :=
  ScoreSeed.by_scores ([g175p0, g175p1, g175p3, g175p4, g175p6] : List (Rule (edge g175))).get 18 6 9 (by decide) (PortOrder.turn_middle (D:=edge g175) (E:=edge g176) (by decide) middle28 (by decide))

def g171p3 : Rule (edge g171) :=
  labelled_rule g171 g175 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg175) (by exact @boundg1) (by decide) (by decide)

def g202 : Edges 13 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (6,8), (9,6), (10,6), (12,0)]

noncomputable def middle34grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0]).get

theorem middle34 : PortOrder.Middle (edge g202) 19 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g202) middle34grade 19 7 9 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (11,5,true,0), (4,1,true,0), (9,6,false,0), (12,0,false,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g202) (edge g37) middle34grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g203 : Edges 11 := [(0,3), (1,0), (1,2), (4,10), (5,4), (5,6), (5,7), (8,5), (9,5)]

theorem boundg203 : Universal (edge g203) 11 :=
  combine_pieces g203 g93 g67 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 4 (by exact @boundg93) (by exact @boundg67) (by decide) (by decide)

def g202p0 : Rule (edge g202) :=
  labelled_rule g202 g37 g203 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 11 (by exact @boundg37) (by exact @boundg203) (by decide) (by decide)

def g204 : Edges 11 := [(0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (7,4), (8,4), (10,0)]

theorem boundg204 : Universal (edge g204) 12 :=
  combine_pieces g204 g101 g44 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg101) (by exact @boundg44) (by decide) (by decide)

def g202p1 : Rule (edge g202) :=
  labelled_rule g202 g204 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg204) (by exact @boundg37) (by decide) (by decide)

def g205 : Edges 12 := [(0,1), (0,4), (1,3), (4,10), (5,4), (5,6), (5,7), (8,5), (9,5), (11,0)]

theorem boundg205 : Universal (edge g205) 14 :=
  combine_pieces g205 g87 g37 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 1 (by exact @boundg87) (by exact @boundg37) (by decide) (by decide)

def g202p2 : Rule (edge g202) :=
  labelled_rule g202 g1 g205 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg1) (by exact @boundg205) (by decide) (by decide)

def g202p3 : Rule (edge g202) :=
  labelled_rule g202 g179 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg179) (by exact @boundg1) (by decide) (by decide)

def g206 : Edges 10 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,8), (9,0)]

theorem boundg206 : Universal (edge g206) 10 :=
  combine_pieces g206 g144 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7]).get
    10 2 (by exact @boundg144) (by exact @boundg9) (by decide) (by decide)

def g202p6 : Rule (edge g202) :=
  labelled_rule g202 g9 g206 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inr (.inl 8), .inr (.inl 9)]).get
    2 10 (by exact @boundg9) (by exact @boundg206) (by decide) (by decide)

theorem boundg202 : Universal (edge g202) 19 :=
  ScoreSeed.by_scores ([g202p0, g202p1, g202p2, g202p3, g202p6] : List (Rule (edge g202))).get 19 7 9 (by decide) middle34

def g171p4 : Rule (edge g171) :=
  labelled_rule g171 g1 g202 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg1) (by exact @boundg202) (by decide) (by decide)

theorem boundg171 : Universal (edge g171) 21 :=
  ScoreSeed.by_scores ([g171p0, g171p1, g171p3, g171p4] : List (Rule (edge g171))).get 21 9 11 (by decide) (PortOrder.turn_middle (D:=edge g171) (E:=edge g172) (by decide) middle27 (by decide))

def g167p3 : Rule (edge g167) :=
  labelled_rule g167 g171 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg171) (by exact @boundg1) (by decide) (by decide)

def g207 : Edges 14 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (7,9), (10,7), (11,7), (13,0)]

def g208 : Edges 14 := [(0,13), (1,0), (1,2), (3,2), (4,2), (5,1), (6,0), (6,7), (7,10), (7,11), (8,7), (9,7), (12,6)]

noncomputable def middle35grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0]).get

theorem middle35 : PortOrder.Middle (edge g208) 21 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g208) middle35grade 21 9 12 {7}
    [(6,7,false,0), (8,7,false,0), (9,7,false,0), (0,6,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (12,6,false,0), (5,1,false,0), (13,0,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g208) (edge g37) middle35grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g209 : Edges 12 := [(0,4), (1,2), (1,3), (4,10), (5,4), (5,6), (5,7), (8,5), (9,5), (11,0)]

theorem boundg209 : Universal (edge g209) 13 :=
  combine_pieces g209 g101 g5 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg101) (by exact @boundg5) (by decide) (by decide)

def g207p1 : Rule (edge g207) :=
  labelled_rule g207 g209 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg209) (by exact @boundg37) (by decide) (by decide)

def g207p2 : Rule (edge g207) :=
  labelled_rule g207 g1 g170 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg1) (by exact @boundg170) (by decide) (by decide)

def g210 : Edges 11 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,9), (10,0)]

theorem boundg210 : Universal (edge g210) 12 :=
  combine_pieces g210 g140 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8]).get
    12 2 (by exact @boundg140) (by exact @boundg9) (by decide) (by decide)

def g207p7 : Rule (edge g207) :=
  labelled_rule g207 g9 g210 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inr (.inl 9), .inr (.inl 10)]).get
    2 12 (by exact @boundg9) (by exact @boundg210) (by decide) (by decide)

def g207p3 : Rule (edge g207) :=
  labelled_rule g207 g202 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg202) (by exact @boundg1) (by decide) (by decide)

theorem boundg207 : Universal (edge g207) 21 :=
  ScoreSeed.by_scores ([g207p1, g207p2, g207p7, g207p3] : List (Rule (edge g207))).get 21 8 11 (by decide) (PortOrder.turn_middle (D:=edge g207) (E:=edge g208) (by decide) middle35 (by decide))

def g167p5 : Rule (edge g167) :=
  labelled_rule g167 g1 g207 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg1) (by exact @boundg207) (by decide) (by decide)

theorem boundg167 : Universal (edge g167) 23 :=
  ScoreSeed.by_scores ([g167p1, g167p2, g167p3, g167p5] : List (Rule (edge g167))).get 23 9 13 (by decide) (PortOrder.turn_middle (D:=edge g167) (E:=edge g168) (by decide) middle26 (by decide))

def g163p3 : Rule (edge g163) :=
  labelled_rule g163 g167 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg167) (by exact @boundg1) (by decide) (by decide)

def g211 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,13), (8,7), (8,9), (8,10), (11,8), (12,8), (14,0)]

noncomputable def middle36grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0]).get

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch
