import Sumner_PortCases10

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g600 : Edges 16 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (7,8), (7,11), (9,8), (10,8), (12,0), (12,13), (14,13), (14,15)]

def g601 : Edges 4 := [(0,1), (2,1), (2,3)]

theorem boundg601 : Universal (edge g601) 4 :=
  PortSmall.certified g601 [(0,1), (1,2), (2,3)] [(0,2), (0,3), (1,3)]
    [([2, 3, 0, 1]).get, ([0, 2, 1, 3]).get, ([1, 3, 2, 0]).get, ([2, 0, 3, 1]).get, ([3, 1, 0, 2]).get] (by decide) (by decide) (by decide)

noncomputable def a36roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩]).get

noncomputable def a36 : PortOrder.Rule (edge g600) :=
  PortOrder.labelled g600 (PortOrder.four 4 0 10 0) (PortOrder.four 4 0 13 0) (PortOrder.four 14 0 13 0)
    (PortOrder.forests g601 g1 g595 g1) (PortOrder.four_bounds g601 g1 g595 g1 (by exact @boundg601) (by exact @boundg1) (by exact @boundg595) (by exact @boundg1))
    a36roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g600.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g601 g1 g595 g1) p)) (a36roles e.1) (a36roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked206679362 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 1=y ∧ ∀ u v,edge g600 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a36 0 1 rfl rfl (by decide) R ht x y xy dx dy

def g602 : Edges 10 := [(1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9)]

def g603 : Edges 5 := [(1,0), (1,2), (3,2), (3,4)]

def g604 : Edges 4 := [(2,1), (2,3)]

def g605 : Edges 3 := [(1,0), (1,2)]

def g605p1 : Rule (edge g605) :=
  labelled_rule g605 g1 g9 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1)]).get
    0 2 (by exact @boundg1) (by exact @boundg9) (by decide) (by decide)

theorem boundg605 : Universal (edge g605) 4 :=
  by_window ([g605p1] : List (Rule (edge g605))).get 4 0 2 (by decide) (by decide)

theorem boundg604 : Universal (edge g604) 4 :=
  combine_pieces g604 g605 g37 ([.inr 0, .inl 0, .inl 1, .inl 2]).get
    4 1 (by exact @boundg605) (by exact @boundg37) (by decide) (by decide)

def g603p1 : Rule (edge g603) :=
  labelled_rule g603 g1 g604 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg1) (by exact @boundg604) (by decide) (by decide)

theorem boundg603 : Universal (edge g603) 8 :=
  by_window ([g603p1] : List (Rule (edge g603))).get 8 0 4 (by decide) (by decide)

theorem boundg602 : Universal (edge g602) 13 :=
  combine_pieces g602 g603 g556 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 8 (by exact @boundg603) (by exact @boundg556) (by decide) (by decide)

noncomputable def a37roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 10)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a37 : PortOrder.Rule (edge g600) :=
  PortOrder.labelled g600 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g554 g602 g1) (PortOrder.four_bounds g1 g554 g602 g1 (by exact @boundg1) (by exact @boundg554) (by exact @boundg602) (by exact @boundg1))
    a37roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g600.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g554 g602 g1) p)) (a37roles e.1) (a37roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case206679362 : Universal (edge g600) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g600))).get ([a36, a37] : List (PortOrder.Rule (edge g600))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles206679362 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩]).get

noncomputable def record206679362 (body : ∀ p,Universal (edge ((PortOrder.forests g601 g1 g595 g1) p)) ((PortOrder.four 4 0 11 0) p)) : PortOrder.Rule (edge g600) :=
  PortOrder.labelled g600 (PortOrder.four 4 0 10 0) (PortOrder.four 4 0 11 0) (PortOrder.four 14 0 11 0) (PortOrder.forests g601 g1 g595 g1) body roles206679362 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g600.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g601 g1 g595 g1) p)) (roles206679362 e.1) (roles206679362 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry206679362 : PortOrder.Entry where
  id := "c16-206679362"
  tree := g600
  left := 0
  right := 1
  size := (PortOrder.four 4 0 10 0)
  budget := (PortOrder.four 4 0 11 0)
  pieces := (PortOrder.forests g601 g1 g595 g1)
  marked := fun body => PortOrder.on_balanced_arc (record206679362 body) 0 1 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 14 0 11 0) p ≤ 14; decide)
  universal := by exact @case206679362

def g606 : Edges 16 := [(1,0), (1,2), (1,7), (3,2), (3,4), (5,4), (6,4), (8,7), (8,9), (8,10), (11,7), (12,0), (12,13), (14,13), (14,15)]

def g607 : Edges 10 := [(2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9)]

theorem boundg607 : Universal (edge g607) 13 :=
  combine_pieces g607 g603 g549 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 8 (by exact @boundg603) (by exact @boundg549) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 4 :=
  combine_pieces g18 g5 g37 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    4 1 (by exact @boundg5) (by exact @boundg37) (by decide) (by decide)

noncomputable def a38roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 10 4 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 10)⟩, .inr ⟨(false,true),(5 : Fin 10)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(6 : Fin 10)⟩, .inr ⟨(false,true),(7 : Fin 10)⟩, .inr ⟨(false,true),(8 : Fin 10)⟩, .inr ⟨(false,true),(9 : Fin 10)⟩]).get

noncomputable def a38 : PortOrder.Rule (edge g606) :=
  PortOrder.labelled g606 (PortOrder.four 0 10 4 0) (PortOrder.four 0 13 4 0) (PortOrder.four 0 13 14 0)
    (PortOrder.forests g1 g607 g18 g1) (PortOrder.four_bounds g1 g607 g18 g1 (by exact @boundg1) (by exact @boundg607) (by exact @boundg18) (by exact @boundg1))
    a38roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g606.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g607 g18 g1) p)) (a38roles e.1) (a38roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked206683162 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 1=x ∧ f 7=y ∧ ∀ u v,edge g606 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a38 1 7 rfl rfl (by decide) R ht x y xy dx dy

theorem case206683162 : Universal (edge g606) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g606))).get ([a38] : List (PortOrder.Rule (edge g606))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles206683162 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 10 4 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 10)⟩, .inr ⟨(false,true),(5 : Fin 10)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(6 : Fin 10)⟩, .inr ⟨(false,true),(7 : Fin 10)⟩, .inr ⟨(false,true),(8 : Fin 10)⟩, .inr ⟨(false,true),(9 : Fin 10)⟩]).get

noncomputable def record206683162 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g607 g18 g1) p)) ((PortOrder.four 0 11 4 0) p)) : PortOrder.Rule (edge g606) :=
  PortOrder.labelled g606 (PortOrder.four 0 10 4 0) (PortOrder.four 0 11 4 0) (PortOrder.four 0 11 14 0) (PortOrder.forests g1 g607 g18 g1) body roles206683162 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g606.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g607 g18 g1) p)) (roles206683162 e.1) (roles206683162 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry206683162 : PortOrder.Entry where
  id := "c16-206683162"
  tree := g606
  left := 1
  right := 7
  size := (PortOrder.four 0 10 4 0)
  budget := (PortOrder.four 0 11 4 0)
  pieces := (PortOrder.forests g1 g607 g18 g1)
  marked := fun body => PortOrder.on_balanced_arc (record206683162 body) 1 7 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 11 14 0) p ≤ 14; decide)
  universal := by exact @case206683162

def g608 : Edges 16 := [(1,0), (1,2), (1,7), (2,3), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (11,7), (12,0), (12,13), (14,13), (15,13)]

def g609 : Edges 10 := [(1,2), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (9,7)]

def g610 : Edges 5 := [(0,1), (1,2), (1,3), (1,4)]

def g610p1 : Rule (edge g610) :=
  labelled_rule g610 g37 g25 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    1 3 (by exact @boundg37) (by exact @boundg25) (by decide) (by decide)

theorem boundg610 : Universal (edge g610) 7 :=
  by_window ([g610p1] : List (Rule (edge g610))).get 7 1 3 (by decide) (by decide)

theorem boundg609 : Universal (edge g609) 12 :=
  combine_pieces g609 g549 g610 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @boundg549) (by exact @boundg610) (by decide) (by decide)

noncomputable def a39roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 10 4 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 10)⟩, .inr ⟨(false,true),(5 : Fin 10)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(6 : Fin 10)⟩, .inr ⟨(false,true),(7 : Fin 10)⟩, .inr ⟨(false,true),(8 : Fin 10)⟩, .inr ⟨(false,true),(9 : Fin 10)⟩]).get

noncomputable def a39 : PortOrder.Rule (edge g608) :=
  PortOrder.labelled g608 (PortOrder.four 0 10 4 0) (PortOrder.four 0 12 4 0) (PortOrder.four 0 12 14 0)
    (PortOrder.forests g1 g609 g18 g1) (PortOrder.four_bounds g1 g609 g18 g1 (by exact @boundg1) (by exact @boundg609) (by exact @boundg18) (by exact @boundg1))
    a39roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g608.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g609 g18 g1) p)) (a39roles e.1) (a39roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked214468140 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 1=x ∧ f 7=y ∧ ∀ u v,edge g608 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a39 1 7 rfl rfl (by decide) R ht x y xy dx dy

theorem case214468140 : Universal (edge g608) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g608))).get ([a39] : List (PortOrder.Rule (edge g608))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles214468140 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 10 4 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 10)⟩, .inr ⟨(false,true),(5 : Fin 10)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(6 : Fin 10)⟩, .inr ⟨(false,true),(7 : Fin 10)⟩, .inr ⟨(false,true),(8 : Fin 10)⟩, .inr ⟨(false,true),(9 : Fin 10)⟩]).get

noncomputable def record214468140 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g609 g18 g1) p)) ((PortOrder.four 0 11 4 0) p)) : PortOrder.Rule (edge g608) :=
  PortOrder.labelled g608 (PortOrder.four 0 10 4 0) (PortOrder.four 0 11 4 0) (PortOrder.four 0 11 14 0) (PortOrder.forests g1 g609 g18 g1) body roles214468140 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g608.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g609 g18 g1) p)) (roles214468140 e.1) (roles214468140 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry214468140 : PortOrder.Entry where
  id := "c16-214468140"
  tree := g608
  left := 1
  right := 7
  size := (PortOrder.four 0 10 4 0)
  budget := (PortOrder.four 0 11 4 0)
  pieces := (PortOrder.forests g1 g609 g18 g1)
  marked := fun body => PortOrder.on_balanced_arc (record214468140 body) 1 7 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 11 14 0) p ≤ 14; decide)
  universal := by exact @case214468140

def g611 : Edges 16 := [(0,1), (0,10), (0,15), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (11,10), (11,12), (11,13), (11,14)]

noncomputable def middle106grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0]).get

theorem middle106 : PortOrder.Middle (edge g611) 30 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g611) middle106grade 30 14 16 {11}
    [(10,11,true,0), (12,11,true,0), (13,11,true,0), (0,10,false,0), (1,0,true,0), (15,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,true,0), (14,11,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g611) (edge g37) middle106grade {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g612 : Edges 15 := [(0,9), (0,14), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13)]

def g613 : Edges 7 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5)]

def g614 : Edges 8 := [(0,1), (2,1), (3,1), (4,1), (6,5), (6,7)]

def g615 : Edges 6 := [(0,1), (0,5)]

theorem boundg615 : Universal (edge g615) 6 :=
  combine_pieces g615 g5 g25 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2]).get
    4 3 (by exact @boundg5) (by exact @boundg25) (by decide) (by decide)

def g613p2 : Rule (edge g613) :=
  labelled_rule g613 g1 g615 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg615) (by decide) (by decide)

theorem boundg613 : Universal (edge g613) 12 :=
  by_window ([g613p2] : List (Rule (edge g613))).get 12 0 6 (by decide) (by decide)

theorem boundg614 : Universal (edge g614) 9 :=
  combine_pieces g614 g529 g605 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    8 4 (by exact @boundg529) (by exact @boundg605) (by decide) (by decide)

theorem boundg612 : Universal (edge g612) 16 :=
  combine_pieces g612 g613 g614 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 9 (by exact @boundg613) (by exact @boundg614) (by decide) (by decide)

def g611p1 : Rule (edge g611) :=
  labelled_rule g611 g612 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg612) (by exact @boundg1) (by decide) (by decide)

def g616 : Edges 15 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13)]

def g617 : Edges 9 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8)]

def g618 : Edges 6 := [(1,0), (1,2), (1,3), (1,4)]

def g619 : Edges 8 := [(2,1), (3,1), (4,1), (5,0), (6,5), (6,7)]

theorem boundg619 : Universal (edge g619) 8 :=
  combine_pieces g619 g120 g560 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3]).get
    6 4 (by exact @boundg120) (by exact @boundg560) (by decide) (by decide)

def g617p1 : Rule (edge g617) :=
  labelled_rule g617 g1 g619 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg619) (by decide) (by decide)

theorem boundg617 : Universal (edge g617) 16 :=
  by_window ([g617p1] : List (Rule (edge g617))).get 16 0 8 (by decide) (by decide)

theorem boundg618 : Universal (edge g618) 8 :=
  combine_pieces g618 g343 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    8 1 (by exact @boundg343) (by exact @boundg37) (by decide) (by decide)

theorem boundg616 : Universal (edge g616) 17 :=
  combine_pieces g616 g617 g618 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 8 (by exact @boundg617) (by exact @boundg618) (by decide) (by decide)

def g611p0 : Rule (edge g611) :=
  labelled_rule g611 g1 g616 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg1) (by exact @boundg616) (by decide) (by decide)

theorem case215010824 : Universal (edge g611) 30 :=
  ScoreSeed.by_scores ([g611p1, g611p0] : List (Rule (edge g611))).get 30 14 16 (by decide) middle106

def g620 : Edges 12 := [(0,6), (0,11), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10)]

noncomputable def roles215010824 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def record215010824 (body : ∀ p,Universal (edge ((PortOrder.forests g44 g1 g620 g1) p)) ((PortOrder.four 2 0 13 0) p)) : PortOrder.Rule (edge g611) :=
  PortOrder.labelled g611 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 13 0) (PortOrder.four 14 0 13 0) (PortOrder.forests g44 g1 g620 g1) body roles215010824 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g611.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g44 g1 g620 g1) p)) (roles215010824 e.1) (roles215010824 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry215010824 : PortOrder.Entry where
  id := "c16-215010824"
  tree := g611
  left := 7
  right := 1
  size := (PortOrder.four 2 0 12 0)
  budget := (PortOrder.four 2 0 13 0)
  pieces := (PortOrder.forests g44 g1 g620 g1)
  marked := fun body => PortOrder.on_balanced_arc (record215010824 body) 7 1 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 14 0 13 0) p ≤ 14; decide)
  universal := by exact @case215010824

def g621 : Edges 16 := [(0,1), (0,10), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (11,10), (11,12), (11,13), (11,14), (15,0)]

noncomputable def a40roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 5 8 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a40 : PortOrder.Rule (edge g621) :=
  PortOrder.labelled g621 (PortOrder.four 1 5 8 0) (PortOrder.four 1 8 9 0) (PortOrder.four 14 8 14 0)
    (PortOrder.forests g37 g343 g614 g1) (PortOrder.four_bounds g37 g343 g614 g1 (by exact @boundg37) (by exact @boundg343) (by exact @boundg614) (by exact @boundg1))
    a40roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g621.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g343 g614 g1) p)) (a40roles e.1) (a40roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked215011848 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 1=y ∧ ∀ u v,edge g621 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a40 0 1 rfl rfl (by decide) R ht x y xy dx dy

noncomputable def middle107grade : Fin 16 → ℕ := ([0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle107 : PortOrder.Middle (edge g621) 30 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g621) middle107grade 30 14 16 {3}
    [(2,3,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (10,0,true,0), (8,7,false,0), (11,10,false,0), (9,8,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (15,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g621) (edge g37) middle107grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g622 : Edges 15 := [(0,9), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13), (14,0)]

def g623 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0)]

noncomputable def middle108grade : Fin 7 → ℕ := ([0, 0, 5, 0, 0, 0, 0]).get

theorem middle108 : PortOrder.Middle (edge g623) 11 5 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g623) middle108grade 11 5 5 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g623) (edge g37) middle108grade {2} ([0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g623p1 : Rule (edge g623) :=
  labelled_rule g623 g76 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg76) (by exact @boundg1) (by decide) (by decide)

def g623p2 : Rule (edge g623) :=
  labelled_rule g623 g1 g322 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg322) (by decide) (by decide)

theorem boundg623 : Universal (edge g623) 11 :=
  ScoreSeed.by_scores ([g623p1, g623p2] : List (Rule (edge g623))).get 11 5 5 (by decide) middle108

theorem boundg622 : Universal (edge g622) 16 :=
  combine_pieces g622 g623 g614 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 9 (by exact @boundg623) (by exact @boundg614) (by decide) (by decide)

def g621p1 : Rule (edge g621) :=
  labelled_rule g621 g622 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg622) (by exact @boundg1) (by decide) (by decide)

def g624 : Edges 14 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13)]

theorem boundg624 : Universal (edge g624) 17 :=
  combine_pieces g624 g617 g343 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    16 8 (by exact @boundg617) (by exact @boundg343) (by decide) (by decide)

def g621p0 : Rule (edge g621) :=
  labelled_rule g621 g37 g624 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
    1 17 (by exact @boundg37) (by exact @boundg624) (by decide) (by decide)

def g625 : Edges 15 := [(0,1), (0,9), (3,2), (4,2), (5,2), (6,1), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13), (14,0)]

def g626 : Edges 11 := [(0,1), (0,5), (2,1), (3,2), (3,4), (6,5), (6,7), (6,8), (6,9), (10,0)]

def g627 : Edges 9 := [(1,0), (2,1), (2,3), (5,4), (5,6), (5,7), (5,8)]

theorem boundg627 : Universal (edge g627) 9 :=
  combine_pieces g627 g343 g560 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 4 (by exact @boundg343) (by exact @boundg560) (by decide) (by decide)

def g626p0 : Rule (edge g626) :=
  labelled_rule g626 g37 g627 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg37) (by exact @boundg627) (by decide) (by decide)

def g628 : Edges 10 := [(0,1), (0,4), (2,1), (5,4), (5,6), (5,7), (5,8), (9,0)]

def g629 : Edges 9 := [(0,1), (0,3), (2,1), (4,3), (4,5), (4,6), (4,7), (8,0)]

noncomputable def middle109grade : Fin 9 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0]).get

theorem middle109 : PortOrder.Middle (edge g629) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g629) middle109grade 14 6 7 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,false,0), (7,4,true,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g629) (edge g37) middle109grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g630 : Edges 8 := [(0,1), (2,1), (3,4), (3,5), (3,6), (7,0)]

theorem boundg630 : Universal (edge g630) 8 :=
  combine_pieces g630 g77 g153 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3]).get
    6 4 (by exact @boundg77) (by exact @boundg153) (by decide) (by decide)

def g629p3 : Rule (edge g629) :=
  labelled_rule g629 g630 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg630) (by exact @boundg1) (by decide) (by decide)

def g631 : Edges 8 := [(0,1), (0,3), (2,1), (7,0)]

theorem boundg631 : Universal (edge g631) 8 :=
  combine_pieces g631 g314 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4]).get
    5 3 (by exact @boundg314) (by exact @boundg25) (by decide) (by decide)

def g629p4 : Rule (edge g629) :=
  labelled_rule g629 g1 g631 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg631) (by decide) (by decide)

theorem boundg629 : Universal (edge g629) 14 :=
  ScoreSeed.by_scores ([g629p3, g629p4] : List (Rule (edge g629))).get 14 6 7 (by decide) middle109

theorem boundg628 : Universal (edge g628) 14 :=
  combine_pieces g628 g629 g37 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 1 (by exact @boundg629) (by exact @boundg37) (by decide) (by decide)

def g626p3 : Rule (edge g626) :=
  labelled_rule g626 g1 g628 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg1) (by exact @boundg628) (by decide) (by decide)

theorem boundg626 : Universal (edge g626) 18 :=
  by_window ([g626p0, g626p3] : List (Rule (edge g626))).get 18 0 9 (by decide) (by decide)

theorem boundg625 : Universal (edge g625) 18 :=
  combine_pieces g625 g626 g120 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @boundg626) (by exact @boundg120) (by decide) (by decide)

def g621p2 : Rule (edge g621) :=
  labelled_rule g621 g1 g625 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg1) (by exact @boundg625) (by decide) (by decide)

theorem case215011848 : Universal (edge g621) 30 :=
  ScoreSeed.by_scores ([g621p1, g621p0, g621p2] : List (Rule (edge g621))).get 30 14 16 (by decide) middle107

noncomputable def roles215011848 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 5 8 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def record215011848 (body : ∀ p,Universal (edge ((PortOrder.forests g37 g343 g614 g1) p)) ((PortOrder.four 1 8 9 0) p)) : PortOrder.Rule (edge g621) :=
  PortOrder.labelled g621 (PortOrder.four 1 5 8 0) (PortOrder.four 1 8 9 0) (PortOrder.four 14 8 14 0) (PortOrder.forests g37 g343 g614 g1) body roles215011848 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g621.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g343 g614 g1) p)) (roles215011848 e.1) (roles215011848 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry215011848 : PortOrder.Entry where
  id := "c16-215011848"
  tree := g621
  left := 0
  right := 1
  size := (PortOrder.four 1 5 8 0)
  budget := (PortOrder.four 1 8 9 0)
  pieces := (PortOrder.forests g37 g343 g614 g1)
  marked := fun body => PortOrder.on_balanced_arc (record215011848 body) 0 1 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 14 8 14 0) p ≤ 14; decide)
  universal := by exact @case215011848

def g632 : Edges 16 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (8,13), (9,10), (11,10), (12,10), (14,13), (15,13)]

def g633 : Edges 12 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,9), (10,9), (11,9)]

def g634 : Edges 8 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6)]

def g635 : Edges 7 := [(1,0), (1,2), (1,6)]

theorem boundg635 : Universal (edge g635) 7 :=
  combine_pieces g635 g29 g25 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3]).get
    6 3 (by exact @boundg29) (by exact @boundg25) (by decide) (by decide)

def g634p3 : Rule (edge g634) :=
  labelled_rule g634 g1 g635 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg635) (by decide) (by decide)

theorem boundg634 : Universal (edge g634) 14 :=
  by_window ([g634p3] : List (Rule (edge g634))).get 14 0 7 (by decide) (by decide)

theorem boundg633 : Universal (edge g633) 14 :=
  combine_pieces g633 g634 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    14 6 (by exact @boundg634) (by exact @boundg22) (by decide) (by decide)

noncomputable def a41roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def a41 : PortOrder.Rule (edge g632) :=
  PortOrder.labelled g632 (PortOrder.four 0 12 2 0) (PortOrder.four 0 14 2 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g633 g9 g1) (PortOrder.four_bounds g1 g633 g9 g1 (by exact @boundg1) (by exact @boundg633) (by exact @boundg9) (by exact @boundg1))
    a41roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g632.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g633 g9 g1) p)) (a41roles e.1) (a41roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked215330812 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 8=x ∧ f 13=y ∧ ∀ u v,edge g632 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a41 8 13 rfl rfl (by decide) R ht x y xy dx dy

theorem case215330812 : Universal (edge g632) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g632))).get ([a41] : List (PortOrder.Rule (edge g632))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles215330812 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def record215330812 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g633 g9 g1) p)) ((PortOrder.four 0 13 2 0) p)) : PortOrder.Rule (edge g632) :=
  PortOrder.labelled g632 (PortOrder.four 0 12 2 0) (PortOrder.four 0 13 2 0) (PortOrder.four 0 13 14 0) (PortOrder.forests g1 g633 g9 g1) body roles215330812 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g632.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g633 g9 g1) p)) (roles215330812 e.1) (roles215330812 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry215330812 : PortOrder.Entry where
  id := "c16-215330812"
  tree := g632
  left := 8
  right := 13
  size := (PortOrder.four 0 12 2 0)
  budget := (PortOrder.four 0 13 2 0)
  pieces := (PortOrder.forests g1 g633 g9 g1)
  marked := fun body => PortOrder.on_balanced_arc (record215330812 body) 8 13 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 13 14 0) p ≤ 14; decide)
  universal := by exact @case215330812

def g636 : Edges 16 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (8,13), (10,9), (10,11), (10,12), (14,13), (15,13)]

def g637 : Edges 12 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (9,8), (9,10), (9,11)]

theorem boundg637 : Universal (edge g637) 14 :=
  combine_pieces g637 g634 g29 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    14 6 (by exact @boundg634) (by exact @boundg29) (by decide) (by decide)

noncomputable def a42roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def a42 : PortOrder.Rule (edge g636) :=
  PortOrder.labelled g636 (PortOrder.four 0 12 2 0) (PortOrder.four 0 14 2 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g637 g9 g1) (PortOrder.four_bounds g1 g637 g9 g1 (by exact @boundg1) (by exact @boundg637) (by exact @boundg9) (by exact @boundg1))
    a42roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g636.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g637 g9 g1) p)) (a42roles e.1) (a42roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked215330815 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 8=x ∧ f 13=y ∧ ∀ u v,edge g636 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a42 8 13 rfl rfl (by decide) R ht x y xy dx dy

theorem case215330815 : Universal (edge g636) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g636))).get ([a42] : List (PortOrder.Rule (edge g636))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles215330815 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def record215330815 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g637 g9 g1) p)) ((PortOrder.four 0 13 2 0) p)) : PortOrder.Rule (edge g636) :=
  PortOrder.labelled g636 (PortOrder.four 0 12 2 0) (PortOrder.four 0 13 2 0) (PortOrder.four 0 13 14 0) (PortOrder.forests g1 g637 g9 g1) body roles215330815 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g636.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g637 g9 g1) p)) (roles215330815 e.1) (roles215330815 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry215330815 : PortOrder.Entry where
  id := "c16-215330815"
  tree := g636
  left := 8
  right := 13
  size := (PortOrder.four 0 12 2 0)
  budget := (PortOrder.four 0 13 2 0)
  pieces := (PortOrder.forests g1 g637 g9 g1)
  marked := fun body => PortOrder.on_balanced_arc (record215330815 body) 8 13 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 13 14 0) p ≤ 14; decide)
  universal := by exact @case215330815

def g638 : Edges 16 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (10,9), (11,9), (12,9), (13,9), (14,9), (15,9)]

def g639 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]

def g640 : Edges 6 := []

def g641 : Edges 7 := []

theorem boundg641 : Universal (edge g641) 7 :=
  linear g641 ([0, 1, 2, 3, 4, 5, 6]).get (by decide) (by decide)

def g639p1 : Rule (edge g639) :=
  labelled_rule g639 g1 g641 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg641) (by decide) (by decide)

theorem boundg639 : Universal (edge g639) 14 :=
  by_window ([g639p1] : List (Rule (edge g639))).get 14 0 7 (by decide) (by decide)

theorem boundg640 : Universal (edge g640) 6 :=
  linear g640 ([0, 1, 2, 3, 4, 5]).get (by decide) (by decide)

noncomputable def a43roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 8 6 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 6)⟩, .inr ⟨(true,false),(1 : Fin 6)⟩, .inr ⟨(true,false),(2 : Fin 6)⟩, .inr ⟨(true,false),(3 : Fin 6)⟩, .inr ⟨(true,false),(4 : Fin 6)⟩, .inr ⟨(true,false),(5 : Fin 6)⟩]).get

noncomputable def a43 : PortOrder.Rule (edge g638) :=
  PortOrder.labelled g638 (PortOrder.four 0 8 6 0) (PortOrder.four 0 14 6 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g639 g640 g1) (PortOrder.four_bounds g1 g639 g640 g1 (by exact @boundg1) (by exact @boundg639) (by exact @boundg640) (by exact @boundg1))
    a43roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g638.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g639 g640 g1) p)) (a43roles e.1) (a43roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked223998902 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 9=y ∧ ∀ u v,edge g638 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a43 0 9 rfl rfl (by decide) R ht x y xy dx dy

def g642 : Edges 15 := [(0,1), (0,8), (9,8), (10,8), (11,8), (12,8), (13,8), (14,8)]

def g643 : Edges 9 := [(0,1), (0,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2)]

def g644 : Edges 8 := [(0,1)]

theorem boundg644 : Universal (edge g644) 8 :=
  combine_pieces g644 g44 g640 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    2 6 (by exact @boundg44) (by exact @boundg640) (by decide) (by decide)

def g643p2 : Rule (edge g643) :=
  labelled_rule g643 g644 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg644) (by exact @boundg1) (by decide) (by decide)

theorem boundg643 : Universal (edge g643) 16 :=
  by_window ([g643p2] : List (Rule (edge g643))).get 16 8 0 (by decide) (by decide)

theorem boundg642 : Universal (edge g642) 16 :=
  combine_pieces g642 g643 g640 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 6 (by exact @boundg643) (by exact @boundg640) (by decide) (by decide)

def g638p2 : Rule (edge g638) :=
  labelled_rule g638 g1 g642 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg642) (by decide) (by decide)

def g645 : Edges 15 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8)]

def g646 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8)]

def g646p2 : Rule (edge g646) :=
  labelled_rule g646 g1 g644 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg644) (by decide) (by decide)

theorem boundg646 : Universal (edge g646) 16 :=
  by_window ([g646p2] : List (Rule (edge g646))).get 16 0 8 (by decide) (by decide)

theorem boundg645 : Universal (edge g645) 16 :=
  combine_pieces g645 g646 g640 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 6 (by exact @boundg646) (by exact @boundg640) (by decide) (by decide)

def g638p9 : Rule (edge g638) :=
  labelled_rule g638 g645 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg645) (by exact @boundg1) (by decide) (by decide)

theorem case223998902 : Universal (edge g638) 30 :=
  PortOrder.balanced ([g638p2, g638p9] : List (Rule (edge g638))).get a43 (by decide) (by decide)

noncomputable def roles223998902 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 8 6 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 6)⟩, .inr ⟨(true,false),(1 : Fin 6)⟩, .inr ⟨(true,false),(2 : Fin 6)⟩, .inr ⟨(true,false),(3 : Fin 6)⟩, .inr ⟨(true,false),(4 : Fin 6)⟩, .inr ⟨(true,false),(5 : Fin 6)⟩]).get

noncomputable def record223998902 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g639 g640 g1) p)) ((PortOrder.four 0 14 6 0) p)) : PortOrder.Rule (edge g638) :=
  PortOrder.labelled g638 (PortOrder.four 0 8 6 0) (PortOrder.four 0 14 6 0) (PortOrder.four 0 14 14 0) (PortOrder.forests g1 g639 g640 g1) body roles223998902 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g638.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g639 g640 g1) p)) (roles223998902 e.1) (roles223998902 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry223998902 : PortOrder.Entry where
  id := "c16-223998902"
  tree := g638
  left := 0
  right := 9
  size := (PortOrder.four 0 8 6 0)
  budget := (PortOrder.four 0 14 6 0)
  pieces := (PortOrder.forests g1 g639 g640 g1)
  marked := fun body => PortOrder.on_balanced_arc (record223998902 body) 0 9 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 14 0) p ≤ 14; decide)
  universal := by exact @case223998902

def g647 : Edges 16 := [(1,0), (1,2), (1,6), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (9,10), (11,10), (12,10), (13,0), (13,14), (13,15)]

def g648 : Edges 12 := [(0,1), (0,5), (2,1), (3,1), (4,1), (6,5), (7,5), (8,9), (10,9), (11,9)]

def g649 : Edges 8 := [(0,1), (0,5), (2,1), (3,1), (4,1), (6,5), (7,5)]

def g650 : Edges 7 := [(0,4), (5,4), (6,4)]

theorem boundg650 : Universal (edge g650) 7 :=
  combine_pieces g650 g22 g25 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3]).get
    6 3 (by exact @boundg22) (by exact @boundg25) (by decide) (by decide)

def g649p1 : Rule (edge g649) :=
  labelled_rule g649 g650 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg650) (by exact @boundg1) (by decide) (by decide)

theorem boundg649 : Universal (edge g649) 14 :=
  by_window ([g649p1] : List (Rule (edge g649))).get 14 7 0 (by decide) (by decide)

theorem boundg648 : Universal (edge g648) 14 :=
  combine_pieces g648 g649 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    14 6 (by exact @boundg649) (by exact @boundg22) (by decide) (by decide)

noncomputable def a44roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a44 : PortOrder.Rule (edge g647) :=
  PortOrder.labelled g647 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g9 g648 g1) (PortOrder.four_bounds g1 g9 g648 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg648) (by exact @boundg1))
    a44roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g647.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g648 g1) p)) (a44roles e.1) (a44roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch
