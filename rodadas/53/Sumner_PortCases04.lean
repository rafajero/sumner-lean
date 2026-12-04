import Sumner_PortCases03

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem middle36 : PortOrder.Middle (edge g211) 24 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g211) middle36grade 24 9 13 {8}
    [(7,8,true,0), (11,8,false,0), (12,8,false,0), (0,7,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (13,7,true,0), (6,1,true,0), (14,0,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g211) (edge g37) middle36grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g211p2 : Rule (edge g211) :=
  labelled_rule g211 g1 g166 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg1) (by exact @boundg166) (by decide) (by decide)

def g212 : Edges 13 := [(0,5), (1,2), (1,3), (1,4), (5,11), (6,5), (6,7), (6,8), (9,6), (10,6), (12,0)]

theorem boundg212 : Universal (edge g212) 15 :=
  combine_pieces g212 g101 g77 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @boundg101) (by exact @boundg77) (by decide) (by decide)

def g211p1 : Rule (edge g211) :=
  labelled_rule g211 g212 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg212) (by exact @boundg37) (by decide) (by decide)

def g211p3 : Rule (edge g211) :=
  labelled_rule g211 g207 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg207) (by exact @boundg1) (by decide) (by decide)

theorem boundg211 : Universal (edge g211) 24 :=
  ScoreSeed.by_scores ([g211p2, g211p1, g211p3] : List (Rule (edge g211))).get 24 9 13 (by decide) middle36

def g163p6 : Rule (edge g163) :=
  labelled_rule g163 g1 g211 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg1) (by exact @boundg211) (by decide) (by decide)

theorem case028385220 : Universal (edge g163) 30 :=
  PortOrder.balanced ([g163p1, g163p2, g163p3, g163p6] : List (Rule (edge g163))).get a7 (by decide) (by decide)

noncomputable def roles028385220 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 7 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def record028385220 (body : ∀ p,Universal (edge ((PortOrder.forests g37 g83 g90 g37) p)) ((PortOrder.four 1 9 7 1) p)) : PortOrder.Rule (edge g163) :=
  PortOrder.labelled g163 (PortOrder.four 1 7 5 1) (PortOrder.four 1 9 7 1) (PortOrder.four 13 9 14 14) (PortOrder.forests g37 g83 g90 g37) body roles028385220 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g163.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g83 g90 g37) p)) (roles028385220 e.1) (roles028385220 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry028385220 : PortOrder.Entry where
  id := "c16-028385220"
  tree := g163
  left := 0
  right := 8
  size := (PortOrder.four 1 7 5 1)
  budget := (PortOrder.four 1 9 7 1)
  pieces := (PortOrder.forests g37 g83 g90 g37)
  marked := fun body => PortOrder.on_balanced_arc (record028385220 body) 0 8 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 13 9 14 14) p ≤ 14; decide)
  universal := by exact @case028385220

def g213 : Edges 16 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,14), (9,8), (9,10), (11,9), (12,9), (13,9), (15,0)]

noncomputable def a8roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 7 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g213) :=
  PortOrder.labelled g213 (PortOrder.four 1 7 5 1) (PortOrder.four 1 11 7 1) (PortOrder.four 13 11 14 14)
    (PortOrder.forests g37 g83 g118 g37) (PortOrder.four_bounds g37 g83 g118 g37 (by exact @boundg37) (by exact @boundg83) (by exact @boundg118) (by exact @boundg37))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g213.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g83 g118 g37) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked028385221 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 8=y ∧ ∀ u v,edge g213 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a8 0 8 rfl rfl (by decide) R ht x y xy dx dy

def g214 : Edges 14 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1), (7,13), (8,7), (8,9), (10,8), (11,8), (12,8)]

theorem boundg214 : Universal (edge g214) 16 :=
  combine_pieces g214 g83 g114 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    11 9 (by exact @boundg83) (by exact @boundg114) (by decide) (by decide)

def g213p0 : Rule (edge g213) :=
  labelled_rule g213 g37 g214 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
    1 16 (by exact @boundg37) (by exact @boundg214) (by decide) (by decide)

def g215 : Edges 14 := [(0,6), (1,2), (1,3), (1,4), (5,1), (6,12), (7,6), (7,8), (9,7), (10,7), (11,7), (13,0)]

theorem boundg215 : Universal (edge g215) 16 :=
  combine_pieces g215 g135 g39 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 7 (by exact @boundg135) (by exact @boundg39) (by decide) (by decide)

def g213p1 : Rule (edge g213) :=
  labelled_rule g213 g215 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg215) (by exact @boundg37) (by decide) (by decide)

def g216 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,13), (8,7), (8,9), (10,8), (11,8), (12,8), (14,0)]

noncomputable def middle37grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0]).get

theorem middle37 : PortOrder.Middle (edge g216) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g216) middle37grade 24 10 13 {8}
    [(7,8,true,0), (10,8,false,0), (11,8,false,0), (12,8,false,0), (0,7,false,0), (13,7,true,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (14,0,false,0), (6,1,true,0), (5,2,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g216) (edge g37) middle37grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g217 : Edges 13 := [(0,5), (1,2), (1,3), (4,1), (5,11), (6,5), (6,7), (8,6), (9,6), (10,6), (12,0)]

theorem boundg217 : Universal (edge g217) 14 :=
  combine_pieces g217 g135 g56 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 5 (by exact @boundg135) (by exact @boundg56) (by decide) (by decide)

def g216p1 : Rule (edge g216) :=
  labelled_rule g216 g217 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 1 (by exact @boundg217) (by exact @boundg37) (by decide) (by decide)

def g216p2 : Rule (edge g216) :=
  labelled_rule g216 g37 g138 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg37) (by exact @boundg138) (by decide) (by decide)

def g218 : Edges 14 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,12), (7,6), (7,8), (9,7), (10,7), (11,7), (13,0)]

noncomputable def middle38grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0]).get

theorem middle38 : PortOrder.Middle (edge g218) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g218) middle38grade 22 10 11 {7}
    [(6,7,true,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (0,6,false,0), (12,6,true,0), (1,0,true,0), (13,0,false,0), (2,1,false,0), (3,2,true,0), (5,1,true,0), (4,2,false,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g218) (edge g37) middle38grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g219 : Edges 12 := [(0,4), (1,0), (1,2), (3,1), (5,11), (6,5), (6,7), (8,6), (9,6), (10,6)]

theorem boundg219 : Universal (edge g219) 12 :=
  combine_pieces g219 g114 g59 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 5 (by exact @boundg114) (by exact @boundg59) (by decide) (by decide)

def g218p0 : Rule (edge g218) :=
  labelled_rule g218 g37 g219 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0]).get
    1 12 (by exact @boundg37) (by exact @boundg219) (by decide) (by decide)

def g220 : Edges 12 := [(0,4), (1,2), (3,1), (4,10), (5,4), (5,6), (7,5), (8,5), (9,5), (11,0)]

theorem boundg220 : Universal (edge g220) 12 :=
  combine_pieces g220 g135 g49 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg135) (by exact @boundg49) (by decide) (by decide)

def g218p1 : Rule (edge g218) :=
  labelled_rule g218 g220 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 1 (by exact @boundg220) (by exact @boundg37) (by decide) (by decide)

def g221 : Edges 13 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,11), (6,5), (6,7), (8,6), (9,6), (10,6), (12,0)]

noncomputable def middle39grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0]).get

theorem middle39 : PortOrder.Middle (edge g221) 19 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g221) middle39grade 19 7 9 {6}
    [(5,6,true,0), (8,6,false,0), (9,6,false,0), (10,6,false,0), (0,5,false,0), (11,5,true,0), (1,0,true,0), (4,1,true,0), (2,1,false,0), (3,2,false,0), (12,0,false,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g221) (edge g37) middle39grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g222 : Edges 11 := [(0,3), (1,0), (2,1), (4,10), (5,4), (5,6), (7,5), (8,5), (9,5)]

theorem boundg222 : Universal (edge g222) 11 :=
  combine_pieces g222 g114 g62 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 4 (by exact @boundg114) (by exact @boundg62) (by decide) (by decide)

def g221p0 : Rule (edge g221) :=
  labelled_rule g221 g37 g222 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 11 (by exact @boundg37) (by exact @boundg222) (by decide) (by decide)

def g223 : Edges 11 := [(0,3), (2,1), (3,9), (4,3), (4,5), (6,4), (7,4), (8,4), (10,0)]

theorem boundg223 : Universal (edge g223) 12 :=
  combine_pieces g223 g135 g7 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg135) (by exact @boundg7) (by decide) (by decide)

def g221p1 : Rule (edge g221) :=
  labelled_rule g221 g223 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg223) (by exact @boundg37) (by decide) (by decide)

def g221p3 : Rule (edge g221) :=
  labelled_rule g221 g1 g158 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg1) (by exact @boundg158) (by decide) (by decide)

def g224 : Edges 12 := [(0,1), (0,4), (2,1), (3,2), (4,10), (5,4), (5,6), (7,5), (8,5), (9,5), (11,0)]

noncomputable def middle40grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle40 : PortOrder.Middle (edge g224) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g224) middle40grade 17 7 8 {5}
    [(4,5,true,0), (7,5,false,0), (8,5,false,0), (9,5,false,0), (0,4,false,0), (10,4,true,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (11,0,false,0), (6,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g224) (edge g37) middle40grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g225 : Edges 10 := [(1,0), (2,1), (3,9), (4,3), (4,5), (6,4), (7,4), (8,4)]

theorem boundg225 : Universal (edge g225) 10 :=
  combine_pieces g225 g114 g193 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg114) (by exact @boundg193) (by decide) (by decide)

def g224p0 : Rule (edge g224) :=
  labelled_rule g224 g37 g225 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg37) (by exact @boundg225) (by decide) (by decide)

def g226 : Edges 10 := [(0,1), (2,1), (3,2), (4,5), (6,4), (7,4), (8,4), (9,0)]

theorem boundg226 : Universal (edge g226) 10 :=
  combine_pieces g226 g118 g65 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4]).get
    7 5 (by exact @boundg118) (by exact @boundg65) (by decide) (by decide)

def g224p4 : Rule (edge g224) :=
  labelled_rule g224 g226 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9]).get
    10 1 (by exact @boundg226) (by exact @boundg37) (by decide) (by decide)

def g224p1 : Rule (edge g224) :=
  labelled_rule g224 g223 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg223) (by exact @boundg1) (by decide) (by decide)

def g227 : Edges 11 := [(0,1), (0,3), (2,1), (3,9), (4,3), (4,5), (6,4), (7,4), (8,4), (10,0)]

def g228 : Edges 9 := [(1,0), (2,8), (3,2), (3,4), (5,3), (6,3), (7,3)]

theorem boundg228 : Universal (edge g228) 9 :=
  combine_pieces g228 g114 g7 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 2 (by exact @boundg114) (by exact @boundg7) (by decide) (by decide)

def g227p0 : Rule (edge g227) :=
  labelled_rule g227 g37 g228 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg37) (by exact @boundg228) (by decide) (by decide)

def g229 : Edges 7 := [(0,1), (0,3), (2,1), (3,5), (6,0)]

theorem boundg229 : Universal (edge g229) 7 :=
  combine_pieces g229 g151 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5]).get
    7 1 (by exact @boundg151) (by exact @boundg37) (by decide) (by decide)

def g227p4 : Rule (edge g227) :=
  labelled_rule g227 g25 g229 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6)]).get
    3 7 (by exact @boundg25) (by exact @boundg229) (by decide) (by decide)

def g230 : Edges 10 := [(0,1), (0,2), (2,8), (3,2), (3,4), (5,3), (6,3), (7,3), (9,0)]

def g231 : Edges 6 := [(0,1), (0,2), (2,4), (5,0)]

theorem boundg231 : Universal (edge g231) 6 :=
  combine_pieces g231 g45 g37 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4]).get
    5 1 (by exact @boundg45) (by exact @boundg37) (by decide) (by decide)

def g230p3 : Rule (edge g230) :=
  labelled_rule g230 g25 g231 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5)]).get
    3 6 (by exact @boundg25) (by exact @boundg231) (by decide) (by decide)

def g232 : Edges 8 := [(1,7), (2,1), (2,3), (4,2), (5,2), (6,2)]

theorem boundg232 : Universal (edge g232) 9 :=
  combine_pieces g232 g114 g37 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 1 (by exact @boundg114) (by exact @boundg37) (by decide) (by decide)

def g230p0 : Rule (edge g230) :=
  labelled_rule g230 g37 g232 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 9 (by exact @boundg37) (by exact @boundg232) (by decide) (by decide)

theorem boundg230 : Universal (edge g230) 13 :=
  by_window ([g230p3, g230p0] : List (Rule (edge g230))).get 13 1 6 (by decide) (by decide)

def g227p2 : Rule (edge g227) :=
  labelled_rule g227 g1 g230 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg1) (by exact @boundg230) (by decide) (by decide)

theorem boundg227 : Universal (edge g227) 14 :=
  by_window ([g227p0, g227p4, g227p2] : List (Rule (edge g227))).get 14 0 7 (by decide) (by decide)

def g224p3 : Rule (edge g224) :=
  labelled_rule g224 g1 g227 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg1) (by exact @boundg227) (by decide) (by decide)

def g233 : Edges 8 := [(0,1), (0,4), (2,1), (3,2), (4,6), (7,0)]

theorem boundg233 : Universal (edge g233) 9 :=
  combine_pieces g233 g196 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inl 6]).get
    9 1 (by exact @boundg196) (by exact @boundg37) (by decide) (by decide)

def g224p5 : Rule (edge g224) :=
  labelled_rule g224 g25 g233 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7)]).get
    3 9 (by exact @boundg25) (by exact @boundg233) (by decide) (by decide)

theorem boundg224 : Universal (edge g224) 17 :=
  ScoreSeed.by_scores ([g224p0, g224p4, g224p1, g224p3, g224p5] : List (Rule (edge g224))).get 17 7 8 (by decide) middle40

def g221p4 : Rule (edge g221) :=
  labelled_rule g221 g224 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg224) (by exact @boundg1) (by decide) (by decide)

def g234 : Edges 9 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,7), (8,0)]

theorem boundg234 : Universal (edge g234) 10 :=
  combine_pieces g234 g200 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inl 6, .inl 7]).get
    10 1 (by exact @boundg200) (by exact @boundg37) (by decide) (by decide)

def g221p6 : Rule (edge g221) :=
  labelled_rule g221 g25 g234 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8)]).get
    3 10 (by exact @boundg25) (by exact @boundg234) (by decide) (by decide)

theorem boundg221 : Universal (edge g221) 19 :=
  ScoreSeed.by_scores ([g221p0, g221p1, g221p3, g221p4, g221p6] : List (Rule (edge g221))).get 19 7 9 (by decide) middle39

def g218p3 : Rule (edge g218) :=
  labelled_rule g218 g221 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg221) (by exact @boundg1) (by decide) (by decide)

def g218p4 : Rule (edge g218) :=
  labelled_rule g218 g1 g154 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg1) (by exact @boundg154) (by decide) (by decide)

theorem boundg218 : Universal (edge g218) 22 :=
  ScoreSeed.by_scores ([g218p0, g218p1, g218p3, g218p4] : List (Rule (edge g218))).get 22 10 11 (by decide) middle38

def g216p3 : Rule (edge g216) :=
  labelled_rule g216 g218 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg218) (by exact @boundg1) (by decide) (by decide)

def g216p5 : Rule (edge g216) :=
  labelled_rule g216 g1 g136 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg1) (by exact @boundg136) (by decide) (by decide)

theorem boundg216 : Universal (edge g216) 24 :=
  ScoreSeed.by_scores ([g216p1, g216p2, g216p3, g216p5] : List (Rule (edge g216))).get 24 10 13 (by decide) middle37

def g213p3 : Rule (edge g213) :=
  labelled_rule g213 g216 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg216) (by exact @boundg1) (by decide) (by decide)

def g213p6 : Rule (edge g213) :=
  labelled_rule g213 g1 g131 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg1) (by exact @boundg131) (by decide) (by decide)

theorem case028385221 : Universal (edge g213) 30 :=
  PortOrder.balanced ([g213p0, g213p1, g213p3, g213p6] : List (Rule (edge g213))).get a8 (by decide) (by decide)

noncomputable def roles028385221 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 7 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def record028385221 (body : ∀ p,Universal (edge ((PortOrder.forests g37 g83 g118 g37) p)) ((PortOrder.four 1 9 7 1) p)) : PortOrder.Rule (edge g213) :=
  PortOrder.labelled g213 (PortOrder.four 1 7 5 1) (PortOrder.four 1 9 7 1) (PortOrder.four 13 9 14 14) (PortOrder.forests g37 g83 g118 g37) body roles028385221 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g213.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g83 g118 g37) p)) (roles028385221 e.1) (roles028385221 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry028385221 : PortOrder.Entry where
  id := "c16-028385221"
  tree := g213
  left := 0
  right := 8
  size := (PortOrder.four 1 7 5 1)
  budget := (PortOrder.four 1 9 7 1)
  pieces := (PortOrder.forests g37 g83 g118 g37)
  marked := fun body => PortOrder.on_balanced_arc (record028385221 body) 0 8 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 13 9 14 14) p ≤ 14; decide)
  universal := by exact @case028385221

def g235 : Edges 16 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (5,2), (6,2), (8,14), (9,8), (9,10), (9,11), (12,9), (13,9), (15,0)]

noncomputable def a9roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 7 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g235) :=
  PortOrder.labelled g235 (PortOrder.four 1 7 5 1) (PortOrder.four 1 10 7 1) (PortOrder.four 13 10 14 14)
    (PortOrder.forests g37 g93 g90 g37) (PortOrder.four_bounds g37 g93 g90 g37 (by exact @boundg37) (by exact @boundg93) (by exact @boundg90) (by exact @boundg37))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g235.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g93 g90 g37) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked028385228 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 8=y ∧ ∀ u v,edge g235 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a9 0 8 rfl rfl (by decide) R ht x y xy dx dy

def g236 : Edges 14 := [(0,6), (1,2), (1,3), (4,1), (5,1), (6,12), (7,6), (7,8), (7,9), (10,7), (11,7), (13,0)]

theorem boundg236 : Universal (edge g236) 16 :=
  combine_pieces g236 g101 g90 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 7 (by exact @boundg101) (by exact @boundg90) (by decide) (by decide)

def g235p1 : Rule (edge g235) :=
  labelled_rule g235 g236 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg236) (by exact @boundg37) (by decide) (by decide)

def g237 : Edges 14 := [(0,6), (1,0), (1,2), (1,3), (4,1), (5,1), (7,13), (8,7), (8,9), (8,10), (11,8), (12,8)]

theorem boundg237 : Universal (edge g237) 17 :=
  combine_pieces g237 g93 g93 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    10 10 (by exact @boundg93) (by exact @boundg93) (by decide) (by decide)

def g235p0 : Rule (edge g235) :=
  labelled_rule g235 g37 g237 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
    1 17 (by exact @boundg37) (by exact @boundg237) (by decide) (by decide)

def g235p2 : Rule (edge g235) :=
  labelled_rule g235 g9 g170 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    2 14 (by exact @boundg9) (by exact @boundg170) (by decide) (by decide)

def g238 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (2,3), (4,2), (5,2), (7,13), (8,7), (8,9), (8,10), (11,8), (12,8), (14,0)]

noncomputable def middle41grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0]).get

theorem middle41 : PortOrder.Middle (edge g238) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g238) middle41grade 24 10 13 {8}
    [(7,8,true,0), (11,8,false,0), (12,8,false,0), (0,7,false,0), (13,7,true,0), (1,0,true,0), (14,0,false,0), (6,1,true,0), (2,1,false,0), (3,2,true,0), (4,2,false,0), (5,2,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g238) (edge g37) middle41grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g239 : Edges 13 := [(0,5), (1,0), (1,2), (3,1), (4,1), (6,12), (7,6), (7,8), (7,9), (10,7), (11,7)]

theorem boundg239 : Universal (edge g239) 14 :=
  combine_pieces g239 g93 g116 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 7 (by exact @boundg93) (by exact @boundg116) (by decide) (by decide)

def g238p0 : Rule (edge g238) :=
  labelled_rule g238 g37 g239 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0]).get
    1 14 (by exact @boundg37) (by exact @boundg239) (by decide) (by decide)

def g240 : Edges 13 := [(0,5), (1,2), (3,1), (4,1), (5,11), (6,5), (6,7), (6,8), (9,6), (10,6), (12,0)]

def g241 : Edges 4 := [(0,1), (2,0), (3,0)]

def g241p0 : Rule (edge g241) :=
  labelled_rule g241 g9 g37 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1]).get
    2 1 (by exact @boundg9) (by exact @boundg37) (by decide) (by decide)

theorem boundg241 : Universal (edge g241) 5 :=
  by_window ([g241p0] : List (Rule (edge g241))).get 5 2 1 (by decide) (by decide)

theorem boundg240 : Universal (edge g240) 14 :=
  combine_pieces g240 g101 g241 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 5 (by exact @boundg101) (by exact @boundg241) (by decide) (by decide)

def g238p1 : Rule (edge g238) :=
  labelled_rule g238 g240 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 1 (by exact @boundg240) (by exact @boundg37) (by decide) (by decide)

def g242 : Edges 14 := [(0,1), (0,6), (1,5), (2,1), (3,2), (4,2), (6,12), (7,6), (7,8), (7,9), (10,7), (11,7), (13,0)]

def g243 : Edges 14 := [(0,13), (1,0), (1,2), (2,3), (2,4), (5,1), (6,0), (6,7), (7,10), (7,11), (8,7), (9,7), (12,6)]

noncomputable def middle42grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0]).get

theorem middle42 : PortOrder.Middle (edge g243) 21 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g243) middle42grade 21 9 12 {7}
    [(6,7,false,0), (8,7,false,0), (9,7,false,0), (0,6,true,0), (12,6,false,0), (1,0,false,0), (2,1,true,0), (5,1,false,0), (3,2,true,0), (4,2,true,0), (13,0,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g243) (edge g37) middle42grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g244 : Edges 12 := [(0,4), (1,0), (2,1), (3,1), (5,11), (6,5), (6,7), (6,8), (9,6), (10,6)]

def g245 : Edges 5 := [(0,4), (1,0), (2,1), (3,1)]

def g245p1 : Rule (edge g245) :=
  labelled_rule g245 g9 g44 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1)]).get
    2 2 (by exact @boundg9) (by exact @boundg44) (by decide) (by decide)

def g245p2 : Rule (edge g245) :=
  labelled_rule g245 g1 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg1) (by exact @boundg62) (by decide) (by decide)

theorem boundg245 : Universal (edge g245) 6 :=
  by_window ([g245p1, g245p2] : List (Rule (edge g245))).get 6 0 2 (by decide) (by decide)

theorem boundg244 : Universal (edge g244) 13 :=
  combine_pieces g244 g93 g245 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg93) (by exact @boundg245) (by decide) (by decide)

def g242p0 : Rule (edge g242) :=
  labelled_rule g242 g37 g244 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0]).get
    1 13 (by exact @boundg37) (by exact @boundg244) (by decide) (by decide)

def g246 : Edges 12 := [(0,4), (2,1), (3,1), (4,10), (5,4), (5,6), (5,7), (8,5), (9,5), (11,0)]

theorem boundg246 : Universal (edge g246) 13 :=
  combine_pieces g246 g101 g14 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg101) (by exact @boundg14) (by decide) (by decide)

def g242p1 : Rule (edge g242) :=
  labelled_rule g242 g246 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg246) (by exact @boundg37) (by decide) (by decide)

def g242p3 : Rule (edge g242) :=
  labelled_rule g242 g1 g175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg1) (by exact @boundg175) (by decide) (by decide)

def g247 : Edges 13 := [(0,1), (0,5), (2,1), (3,2), (4,2), (5,11), (6,5), (6,7), (6,8), (9,6), (10,6), (12,0)]

def g248 : Edges 13 := [(0,12), (1,0), (1,2), (2,3), (2,4), (5,0), (5,6), (6,9), (6,10), (7,6), (8,6), (11,5)]

noncomputable def middle43grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0]).get

theorem middle43 : PortOrder.Middle (edge g248) 18 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g248) middle43grade 18 8 11 {6}
    [(5,6,false,0), (7,6,false,0), (8,6,false,0), (0,5,true,0), (11,5,false,0), (1,0,false,0), (2,1,true,0), (3,2,true,0), (4,2,true,0), (12,0,true,0), (9,6,true,0), (10,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g248) (edge g37) middle43grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 11 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g249 : Edges 10 := [(0,1), (0,5), (2,1), (3,2), (4,2), (5,8), (9,0)]

def g250 : Edges 8 := [(0,1), (0,5), (2,1), (3,2), (4,2), (5,6), (7,0)]

def g251 : Edges 6 := [(1,0), (2,1), (3,1), (4,5)]

def g252 : Edges 4 := [(1,0), (2,1), (3,1)]

def g252p1 : Rule (edge g252) :=
  labelled_rule g252 g9 g37 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1]).get
    2 1 (by exact @boundg9) (by exact @boundg37) (by decide) (by decide)

theorem boundg252 : Universal (edge g252) 5 :=
  by_window ([g252p1] : List (Rule (edge g252))).get 5 2 1 (by decide) (by decide)

theorem boundg251 : Universal (edge g251) 6 :=
  combine_pieces g251 g252 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1]).get
    5 2 (by exact @boundg252) (by exact @boundg44) (by decide) (by decide)

def g250p0 : Rule (edge g250) :=
  labelled_rule g250 g37 g251 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg37) (by exact @boundg251) (by decide) (by decide)

def g250p2 : Rule (edge g250) :=
  labelled_rule g250 g9 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @boundg9) (by exact @boundg45) (by decide) (by decide)

def g250p3 : Rule (edge g250) :=
  labelled_rule g250 g1 g196 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg1) (by exact @boundg196) (by decide) (by decide)

theorem boundg250 : Universal (edge g250) 10 :=
  by_window ([g250p0, g250p2, g250p3] : List (Rule (edge g250))).get 10 0 5 (by decide) (by decide)

theorem boundg249 : Universal (edge g249) 10 :=
  combine_pieces g249 g250 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7]).get
    10 2 (by exact @boundg250) (by exact @boundg9) (by decide) (by decide)

def g247p6 : Rule (edge g247) :=
  labelled_rule g247 g9 g249 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inr (.inl 8), .inr (.inl 9)]).get
    2 10 (by exact @boundg9) (by exact @boundg249) (by decide) (by decide)

def g247p1 : Rule (edge g247) :=
  labelled_rule g247 g246 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg246) (by exact @boundg1) (by decide) (by decide)

def g247p3 : Rule (edge g247) :=
  labelled_rule g247 g1 g190 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg1) (by exact @boundg190) (by decide) (by decide)

def g253 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,6), (5,7), (8,5), (9,5), (10,0)]

def g254 : Edges 6 := [(0,1), (2,1), (3,2), (4,2), (5,0)]

def g254p2 : Rule (edge g254) :=
  labelled_rule g254 g9 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2)]).get
    2 3 (by exact @boundg9) (by exact @boundg49) (by decide) (by decide)

def g254p3 : Rule (edge g254) :=
  labelled_rule g254 g1 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg65) (by decide) (by decide)

theorem boundg254 : Universal (edge g254) 7 :=
  by_window ([g254p2, g254p3] : List (Rule (edge g254))).get 7 0 3 (by decide) (by decide)

theorem boundg253 : Universal (edge g253) 12 :=
  combine_pieces g253 g90 g254 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5]).get
    7 7 (by exact @boundg90) (by exact @boundg254) (by decide) (by decide)

def g247p5 : Rule (edge g247) :=
  labelled_rule g247 g253 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10]).get
    12 1 (by exact @boundg253) (by exact @boundg37) (by decide) (by decide)

theorem boundg247 : Universal (edge g247) 18 :=
  ScoreSeed.by_scores ([g247p6, g247p1, g247p3, g247p5] : List (Rule (edge g247))).get 18 6 9 (by decide) (PortOrder.turn_middle (D:=edge g247) (E:=edge g248) (by decide) middle43 (by decide))

def g242p5 : Rule (edge g242) :=
  labelled_rule g242 g247 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg247) (by exact @boundg1) (by decide) (by decide)

def g255 : Edges 11 := [(0,1), (0,6), (1,5), (2,1), (3,2), (4,2), (6,9), (10,0)]

def g256 : Edges 9 := [(0,1), (0,6), (1,5), (2,1), (3,2), (4,2), (6,7), (8,0)]

noncomputable def middle44grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle44 : PortOrder.Middle (edge g256) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g256) middle44grade 12 5 6 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (3,2,false,0), (4,2,false,0), (7,6,true,0), (8,0,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g256) (edge g37) middle44grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g257 : Edges 7 := [(0,4), (1,0), (2,1), (3,1), (5,6)]

theorem boundg257 : Universal (edge g257) 7 :=
  combine_pieces g257 g245 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    6 2 (by exact @boundg245) (by exact @boundg44) (by decide) (by decide)

def g256p0 : Rule (edge g256) :=
  labelled_rule g256 g37 g257 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg37) (by exact @boundg257) (by decide) (by decide)

def g258 : Edges 7 := [(0,4), (2,1), (3,1), (4,5), (6,0)]

theorem boundg258 : Universal (edge g258) 7 :=
  combine_pieces g258 g14 g40 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3]).get
    4 4 (by exact @boundg14) (by exact @boundg40) (by decide) (by decide)

def g256p1 : Rule (edge g256) :=
  labelled_rule g256 g258 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg258) (by exact @boundg37) (by decide) (by decide)

def g256p3 : Rule (edge g256) :=
  labelled_rule g256 g1 g200 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg200) (by decide) (by decide)

def g256p5 : Rule (edge g256) :=
  labelled_rule g256 g250 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg250) (by exact @boundg1) (by decide) (by decide)

theorem boundg256 : Universal (edge g256) 12 :=
  ScoreSeed.by_scores ([g256p0, g256p1, g256p3, g256p5] : List (Rule (edge g256))).get 12 5 6 (by decide) middle44

theorem boundg255 : Universal (edge g255) 12 :=
  combine_pieces g255 g256 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8]).get
    12 2 (by exact @boundg256) (by exact @boundg9) (by decide) (by decide)

def g242p7 : Rule (edge g242) :=
  labelled_rule g242 g9 g255 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inr (.inl 9), .inr (.inl 10)]).get
    2 12 (by exact @boundg9) (by exact @boundg255) (by decide) (by decide)

theorem boundg242 : Universal (edge g242) 21 :=
  ScoreSeed.by_scores ([g242p0, g242p1, g242p3, g242p5, g242p7] : List (Rule (edge g242))).get 21 8 11 (by decide) (PortOrder.turn_middle (D:=edge g242) (E:=edge g243) (by decide) middle42 (by decide))

def g238p3 : Rule (edge g238) :=
  labelled_rule g238 g242 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg242) (by exact @boundg1) (by decide) (by decide)

def g238p4 : Rule (edge g238) :=
  labelled_rule g238 g1 g171 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg1) (by exact @boundg171) (by decide) (by decide)

theorem boundg238 : Universal (edge g238) 24 :=
  ScoreSeed.by_scores ([g238p0, g238p1, g238p3, g238p4] : List (Rule (edge g238))).get 24 10 13 (by decide) middle41

def g235p3 : Rule (edge g235) :=
  labelled_rule g235 g238 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg238) (by exact @boundg1) (by decide) (by decide)

def g235p5 : Rule (edge g235) :=
  labelled_rule g235 g1 g167 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 23 (by exact @boundg1) (by exact @boundg167) (by decide) (by decide)

theorem case028385228 : Universal (edge g235) 30 :=
  PortOrder.balanced ([g235p1, g235p0, g235p2, g235p3, g235p5] : List (Rule (edge g235))).get a9 (by decide) (by decide)

noncomputable def roles028385228 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 7 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def record028385228 (body : ∀ p,Universal (edge ((PortOrder.forests g37 g93 g90 g37) p)) ((PortOrder.four 1 9 7 1) p)) : PortOrder.Rule (edge g235) :=
  PortOrder.labelled g235 (PortOrder.four 1 7 5 1) (PortOrder.four 1 9 7 1) (PortOrder.four 13 9 14 14) (PortOrder.forests g37 g93 g90 g37) body roles028385228 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g235.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g93 g90 g37) p)) (roles028385228 e.1) (roles028385228 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry028385228 : PortOrder.Entry where
  id := "c16-028385228"
  tree := g235
  left := 0
  right := 8
  size := (PortOrder.four 1 7 5 1)
  budget := (PortOrder.four 1 9 7 1)
  pieces := (PortOrder.forests g37 g93 g90 g37)
  marked := fun body => PortOrder.on_balanced_arc (record028385228 body) 0 8 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 13 9 14 14) p ≤ 14; decide)
  universal := by exact @case028385228

def g259 : Edges 16 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (5,2), (6,2), (8,14), (9,8), (9,10), (11,9), (12,9), (13,9), (15,0)]

noncomputable def a10roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 7 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g259) :=
  PortOrder.labelled g259 (PortOrder.four 1 7 5 1) (PortOrder.four 1 10 7 1) (PortOrder.four 13 10 14 14)
    (PortOrder.forests g37 g93 g118 g37) (PortOrder.four_bounds g37 g93 g118 g37 (by exact @boundg37) (by exact @boundg93) (by exact @boundg118) (by exact @boundg37))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g259.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g93 g118 g37) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked028385229 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 8=y ∧ ∀ u v,edge g259 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a10 0 8 rfl rfl (by decide) R ht x y xy dx dy

def g260 : Edges 14 := [(0,6), (1,0), (1,2), (1,3), (4,1), (5,1), (7,13), (8,7), (8,9), (10,8), (11,8), (12,8)]

theorem boundg260 : Universal (edge g260) 16 :=
  combine_pieces g260 g93 g114 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    10 9 (by exact @boundg93) (by exact @boundg114) (by decide) (by decide)

def g259p0 : Rule (edge g259) :=
  labelled_rule g259 g37 g260 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
    1 16 (by exact @boundg37) (by exact @boundg260) (by decide) (by decide)

def g261 : Edges 14 := [(0,6), (1,2), (1,3), (4,1), (5,1), (6,12), (7,6), (7,8), (9,7), (10,7), (11,7), (13,0)]

theorem boundg261 : Universal (edge g261) 16 :=
  combine_pieces g261 g135 g90 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 7 (by exact @boundg135) (by exact @boundg90) (by decide) (by decide)

def g259p1 : Rule (edge g259) :=
  labelled_rule g259 g261 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg261) (by exact @boundg37) (by decide) (by decide)

def g262 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (2,3), (4,2), (5,2), (7,13), (8,7), (8,9), (10,8), (11,8), (12,8), (14,0)]

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch
