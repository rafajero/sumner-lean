import Sumner_PortCases09

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def roles125393888 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def record125393888 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g8 g566 g1) p)) ((PortOrder.four 0 4 11 0) p)) : PortOrder.Rule (edge g565) :=
  PortOrder.labelled g565 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0) (PortOrder.forests g1 g8 g566 g1) body roles125393888 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g565.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g8 g566 g1) p)) (roles125393888 e.1) (roles125393888 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry125393888 : PortOrder.Entry where
  id := "c16-125393888"
  tree := g565
  left := 11
  right := 0
  size := (PortOrder.four 0 4 10 0)
  budget := (PortOrder.four 0 4 11 0)
  pieces := (PortOrder.forests g1 g8 g566 g1)
  marked := fun body => PortOrder.on_balanced_arc (record125393888 body) 11 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 11 0) p ≤ 14; decide)
  universal := by exact @case125393888

def g567 : Edges 16 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

noncomputable def a24roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a24 : PortOrder.Rule (edge g567) :=
  PortOrder.labelled g567 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g500 g566 g1) (PortOrder.four_bounds g1 g500 g566 g1 (by exact @boundg1) (by exact @boundg500) (by exact @boundg566) (by exact @boundg1))
    a24roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g567.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g500 g566 g1) p)) (a24roles e.1) (a24roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked125393889 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 11=x ∧ f 0=y ∧ ∀ u v,edge g567 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a24 11 0 rfl rfl (by decide) R ht x y xy dx dy

theorem case125393889 : Universal (edge g567) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g567))).get ([a24] : List (PortOrder.Rule (edge g567))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles125393889 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def record125393889 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g500 g566 g1) p)) ((PortOrder.four 0 4 11 0) p)) : PortOrder.Rule (edge g567) :=
  PortOrder.labelled g567 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0) (PortOrder.forests g1 g500 g566 g1) body roles125393889 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g567.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g500 g566 g1) p)) (roles125393889 e.1) (roles125393889 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry125393889 : PortOrder.Entry where
  id := "c16-125393889"
  tree := g567
  left := 11
  right := 0
  size := (PortOrder.four 0 4 10 0)
  budget := (PortOrder.four 0 4 11 0)
  pieces := (PortOrder.forests g1 g500 g566 g1)
  marked := fun body => PortOrder.on_balanced_arc (record125393889 body) 11 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 11 0) p ≤ 14; decide)
  universal := by exact @case125393889

def g568 : Edges 16 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g569 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,6), (7,6), (8,7), (9,6)]

def g570 : Edges 5 := [(0,1), (2,1), (3,2), (4,1)]

def g570p0 : Rule (edge g570) :=
  labelled_rule g570 g1 g500 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg1) (by exact @boundg500) (by decide) (by decide)

noncomputable def a25roles : Fin 5 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 0 2 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 2)⟩, .inl true, .inl false, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def a25 : PortOrder.Rule (edge g570) :=
  PortOrder.labelled g570 (PortOrder.four 1 0 2 0) (PortOrder.four 1 0 2 0) (PortOrder.four 3 0 2 0)
    (PortOrder.forests g37 g1 g9 g1) (PortOrder.four_bounds g37 g1 g9 g1 (by exact @boundg37) (by exact @boundg1) (by exact @boundg9) (by exact @boundg1))
    a25roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g570.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g1 g9 g1) p)) (a25roles e.1) (a25roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg570 : Universal (edge g570) 7 :=
  PortOrder.by_crossing ([g570p0] : List (Rule (edge g570))).get ([a25] : List (PortOrder.Rule (edge g570))).get 7 3 (by decide) (by decide) (by decide)

theorem boundg569 : Universal (edge g569) 12 :=
  combine_pieces g569 g549 g570 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 7 (by exact @boundg549) (by exact @boundg570) (by decide) (by decide)

noncomputable def a26roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a26 : PortOrder.Rule (edge g568) :=
  PortOrder.labelled g568 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g500 g569 g1) (PortOrder.four_bounds g1 g500 g569 g1 (by exact @boundg1) (by exact @boundg500) (by exact @boundg569) (by exact @boundg1))
    a26roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g568.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g500 g569 g1) p)) (a26roles e.1) (a26roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked125393898 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 11=x ∧ f 0=y ∧ ∀ u v,edge g568 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a26 11 0 rfl rfl (by decide) R ht x y xy dx dy

theorem case125393898 : Universal (edge g568) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g568))).get ([a26] : List (PortOrder.Rule (edge g568))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles125393898 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def record125393898 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g500 g569 g1) p)) ((PortOrder.four 0 4 11 0) p)) : PortOrder.Rule (edge g568) :=
  PortOrder.labelled g568 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0) (PortOrder.forests g1 g500 g569 g1) body roles125393898 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g568.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g500 g569 g1) p)) (roles125393898 e.1) (roles125393898 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry125393898 : PortOrder.Entry where
  id := "c16-125393898"
  tree := g568
  left := 11
  right := 0
  size := (PortOrder.four 0 4 10 0)
  budget := (PortOrder.four 0 4 11 0)
  pieces := (PortOrder.forests g1 g500 g569 g1)
  marked := fun body => PortOrder.on_balanced_arc (record125393898 body) 11 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 11 0) p ≤ 14; decide)
  universal := by exact @case125393898

def g571 : Edges 16 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (13,14), (15,12)]

def g572 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,6), (7,6), (7,8), (9,6)]

theorem boundg572 : Universal (edge g572) 12 :=
  combine_pieces g572 g33 g559 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @boundg33) (by exact @boundg559) (by decide) (by decide)

noncomputable def a27roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a27 : PortOrder.Rule (edge g571) :=
  PortOrder.labelled g571 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g8 g572 g1) (PortOrder.four_bounds g1 g8 g572 g1 (by exact @boundg1) (by exact @boundg8) (by exact @boundg572) (by exact @boundg1))
    a27roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g571.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g8 g572 g1) p)) (a27roles e.1) (a27roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked125394024 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 11=x ∧ f 0=y ∧ ∀ u v,edge g571 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a27 11 0 rfl rfl (by decide) R ht x y xy dx dy

theorem case125394024 : Universal (edge g571) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g571))).get ([a27] : List (PortOrder.Rule (edge g571))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles125394024 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def record125394024 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g8 g572 g1) p)) ((PortOrder.four 0 4 11 0) p)) : PortOrder.Rule (edge g571) :=
  PortOrder.labelled g571 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0) (PortOrder.forests g1 g8 g572 g1) body roles125394024 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g571.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g8 g572 g1) p)) (roles125394024 e.1) (roles125394024 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry125394024 : PortOrder.Entry where
  id := "c16-125394024"
  tree := g571
  left := 11
  right := 0
  size := (PortOrder.four 0 4 10 0)
  budget := (PortOrder.four 0 4 11 0)
  pieces := (PortOrder.forests g1 g8 g572 g1)
  marked := fun body => PortOrder.on_balanced_arc (record125394024 body) 11 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 11 0) p ≤ 14; decide)
  universal := by exact @case125394024

def g573 : Edges 16 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

noncomputable def a28roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a28 : PortOrder.Rule (edge g573) :=
  PortOrder.labelled g573 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g500 g572 g1) (PortOrder.four_bounds g1 g500 g572 g1 (by exact @boundg1) (by exact @boundg500) (by exact @boundg572) (by exact @boundg1))
    a28roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g573.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g500 g572 g1) p)) (a28roles e.1) (a28roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked125394025 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 11=x ∧ f 0=y ∧ ∀ u v,edge g573 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a28 11 0 rfl rfl (by decide) R ht x y xy dx dy

theorem case125394025 : Universal (edge g573) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g573))).get ([a28] : List (PortOrder.Rule (edge g573))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles125394025 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def record125394025 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g500 g572 g1) p)) ((PortOrder.four 0 4 11 0) p)) : PortOrder.Rule (edge g573) :=
  PortOrder.labelled g573 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0) (PortOrder.forests g1 g500 g572 g1) body roles125394025 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g573.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g500 g572 g1) p)) (roles125394025 e.1) (roles125394025 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry125394025 : PortOrder.Entry where
  id := "c16-125394025"
  tree := g573
  left := 11
  right := 0
  size := (PortOrder.four 0 4 10 0)
  budget := (PortOrder.four 0 4 11 0)
  pieces := (PortOrder.forests g1 g500 g572 g1)
  marked := fun body => PortOrder.on_balanced_arc (record125394025 body) 11 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 11 0) p ≤ 14; decide)
  universal := by exact @case125394025

def g574 : Edges 16 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g575 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,6), (7,6), (8,7), (9,6)]

theorem boundg575 : Universal (edge g575) 12 :=
  combine_pieces g575 g559 g570 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    7 7 (by exact @boundg559) (by exact @boundg570) (by decide) (by decide)

noncomputable def a29roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a29 : PortOrder.Rule (edge g574) :=
  PortOrder.labelled g574 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g500 g575 g1) (PortOrder.four_bounds g1 g500 g575 g1 (by exact @boundg1) (by exact @boundg500) (by exact @boundg575) (by exact @boundg1))
    a29roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g574.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g500 g575 g1) p)) (a29roles e.1) (a29roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked125394034 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 11=x ∧ f 0=y ∧ ∀ u v,edge g574 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a29 11 0 rfl rfl (by decide) R ht x y xy dx dy

theorem case125394034 : Universal (edge g574) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g574))).get ([a29] : List (PortOrder.Rule (edge g574))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles125394034 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def record125394034 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g500 g575 g1) p)) ((PortOrder.four 0 4 11 0) p)) : PortOrder.Rule (edge g574) :=
  PortOrder.labelled g574 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0) (PortOrder.forests g1 g500 g575 g1) body roles125394034 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g574.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g500 g575 g1) p)) (roles125394034 e.1) (roles125394034 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry125394034 : PortOrder.Entry where
  id := "c16-125394034"
  tree := g574
  left := 11
  right := 0
  size := (PortOrder.four 0 4 10 0)
  budget := (PortOrder.four 0 4 11 0)
  pieces := (PortOrder.forests g1 g500 g575 g1)
  marked := fun body => PortOrder.on_balanced_arc (record125394034 body) 11 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 11 0) p ≤ 14; decide)
  universal := by exact @case125394034

def g576 : Edges 16 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (13,14), (15,12)]

def g577 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (5,6), (7,6), (7,8), (9,6)]

theorem boundg577 : Universal (edge g577) 11 :=
  combine_pieces g577 g33 g563 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @boundg33) (by exact @boundg563) (by decide) (by decide)

noncomputable def a30roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a30 : PortOrder.Rule (edge g576) :=
  PortOrder.labelled g576 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0)
    (PortOrder.forests g1 g8 g577 g1) (PortOrder.four_bounds g1 g8 g577 g1 (by exact @boundg1) (by exact @boundg8) (by exact @boundg577) (by exact @boundg1))
    a30roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g576.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g8 g577 g1) p)) (a30roles e.1) (a30roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked125394296 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 11=x ∧ f 0=y ∧ ∀ u v,edge g576 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a30 11 0 rfl rfl (by decide) R ht x y xy dx dy

theorem case125394296 : Universal (edge g576) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g576))).get ([a30] : List (PortOrder.Rule (edge g576))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles125394296 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def record125394296 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g8 g577 g1) p)) ((PortOrder.four 0 4 11 0) p)) : PortOrder.Rule (edge g576) :=
  PortOrder.labelled g576 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0) (PortOrder.forests g1 g8 g577 g1) body roles125394296 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g576.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g8 g577 g1) p)) (roles125394296 e.1) (roles125394296 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry125394296 : PortOrder.Entry where
  id := "c16-125394296"
  tree := g576
  left := 11
  right := 0
  size := (PortOrder.four 0 4 10 0)
  budget := (PortOrder.four 0 4 11 0)
  pieces := (PortOrder.forests g1 g8 g577 g1)
  marked := fun body => PortOrder.on_balanced_arc (record125394296 body) 11 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 11 0) p ≤ 14; decide)
  universal := by exact @case125394296

def g578 : Edges 16 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

noncomputable def a31roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a31 : PortOrder.Rule (edge g578) :=
  PortOrder.labelled g578 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0)
    (PortOrder.forests g1 g500 g577 g1) (PortOrder.four_bounds g1 g500 g577 g1 (by exact @boundg1) (by exact @boundg500) (by exact @boundg577) (by exact @boundg1))
    a31roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g578.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g500 g577 g1) p)) (a31roles e.1) (a31roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked125394297 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 11=x ∧ f 0=y ∧ ∀ u v,edge g578 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a31 11 0 rfl rfl (by decide) R ht x y xy dx dy

def g579 : Edges 15 := [(1,0), (2,1), (3,2), (4,2), (5,6), (7,6), (7,8), (9,6), (10,11), (12,11), (13,12), (14,11)]

def g580 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (5,6), (7,6), (8,7), (9,6)]

theorem boundg580 : Universal (edge g580) 11 :=
  combine_pieces g580 g570 g563 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 6 (by exact @boundg570) (by exact @boundg563) (by decide) (by decide)

theorem boundg579 : Universal (edge g579) 16 :=
  combine_pieces g579 g33 g580 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg33) (by exact @boundg580) (by decide) (by decide)

def g578p0 : Rule (edge g578) :=
  labelled_rule g578 g579 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg579) (by exact @boundg1) (by decide) (by decide)

def g581 : Edges 15 := [(1,0), (2,1), (3,2), (4,3), (5,3), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11), (13,12), (14,11)]

def g582 : Edges 11 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7)]

def g583 : Edges 10 := [(1,0), (2,1), (3,2), (4,3), (5,3), (7,6), (8,7), (9,6)]

def g584 : Edges 6 := [(1,0), (2,1), (3,2), (4,3), (5,3)]

def g584p3 : Rule (edge g584) :=
  labelled_rule g584 g9 g193 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 3 (by exact @boundg9) (by exact @boundg193) (by decide) (by decide)

def g585 : Edges 5 := [(1,0), (2,1), (3,2), (4,3)]

theorem boundg585 : Universal (edge g585) 5 :=
  linear g585 ([4, 3, 2, 1, 0]).get (by decide) (by decide)

def g584p4 : Rule (edge g584) :=
  labelled_rule g584 g1 g585 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg585) (by decide) (by decide)

theorem boundg584 : Universal (edge g584) 7 :=
  by_window ([g584p3, g584p4] : List (Rule (edge g584))).get 7 0 3 (by decide) (by decide)

theorem boundg583 : Universal (edge g583) 10 :=
  combine_pieces g583 g584 g500 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    7 4 (by exact @boundg584) (by exact @boundg500) (by decide) (by decide)

def g582p6 : Rule (edge g582) :=
  labelled_rule g582 g1 g583 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg583) (by decide) (by decide)

def g586 : Edges 6 := [(1,0), (1,2), (3,2), (4,3), (5,2)]

def g587 : Edges 5 := [(2,1), (3,2), (4,1)]

theorem boundg587 : Universal (edge g587) 5 :=
  combine_pieces g587 g37 g500 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3]).get
    1 4 (by exact @boundg37) (by exact @boundg500) (by decide) (by decide)

def g586p1 : Rule (edge g586) :=
  labelled_rule g586 g1 g587 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg587) (by decide) (by decide)

def g586p3 : Rule (edge g586) :=
  labelled_rule g586 g37 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg37) (by exact @boundg24) (by decide) (by decide)

theorem boundg586 : Universal (edge g586) 8 :=
  by_window ([g586p1, g586p3] : List (Rule (edge g586))).get 8 0 4 (by decide) (by decide)

def g582p1 : Rule (edge g582) :=
  labelled_rule g582 g252 g586 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 8 (by exact @boundg252) (by exact @boundg586) (by decide) (by decide)

theorem boundg582 : Universal (edge g582) 16 :=
  by_window ([g582p6, g582p1] : List (Rule (edge g582))).get 16 0 8 (by decide) (by decide)

theorem boundg581 : Universal (edge g581) 16 :=
  combine_pieces g581 g582 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @boundg582) (by exact @boundg8) (by decide) (by decide)

def g578p6 : Rule (edge g578) :=
  labelled_rule g578 g1 g581 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg581) (by decide) (by decide)

theorem case125394297 : Universal (edge g578) 30 :=
  PortOrder.balanced ([g578p0, g578p6] : List (Rule (edge g578))).get a31 (by decide) (by decide)

noncomputable def roles125394297 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def record125394297 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g500 g577 g1) p)) ((PortOrder.four 0 4 11 0) p)) : PortOrder.Rule (edge g578) :=
  PortOrder.labelled g578 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0) (PortOrder.forests g1 g500 g577 g1) body roles125394297 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g578.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g500 g577 g1) p)) (roles125394297 e.1) (roles125394297 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry125394297 : PortOrder.Entry where
  id := "c16-125394297"
  tree := g578
  left := 11
  right := 0
  size := (PortOrder.four 0 4 10 0)
  budget := (PortOrder.four 0 4 11 0)
  pieces := (PortOrder.forests g1 g500 g577 g1)
  marked := fun body => PortOrder.on_balanced_arc (record125394297 body) 11 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 11 0) p ≤ 14; decide)
  universal := by exact @case125394297

def g588 : Edges 16 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

noncomputable def a32roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a32 : PortOrder.Rule (edge g588) :=
  PortOrder.labelled g588 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0)
    (PortOrder.forests g1 g500 g580 g1) (PortOrder.four_bounds g1 g500 g580 g1 (by exact @boundg1) (by exact @boundg500) (by exact @boundg580) (by exact @boundg1))
    a32roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g588.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g500 g580 g1) p)) (a32roles e.1) (a32roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked125394306 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 11=x ∧ f 0=y ∧ ∀ u v,edge g588 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a32 11 0 rfl rfl (by decide) R ht x y xy dx dy

def g589 : Edges 15 := [(1,0), (2,1), (3,2), (4,2), (5,6), (7,6), (8,7), (9,6), (10,11), (12,11), (13,12), (14,11)]

theorem boundg589 : Universal (edge g589) 16 :=
  combine_pieces g589 g570 g580 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    7 11 (by exact @boundg570) (by exact @boundg580) (by decide) (by decide)

def g588p0 : Rule (edge g588) :=
  labelled_rule g588 g589 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg589) (by exact @boundg1) (by decide) (by decide)

def g590 : Edges 15 := [(1,0), (2,1), (3,2), (4,3), (5,3), (7,6), (8,7), (9,6), (10,0), (10,11), (12,11), (13,12), (14,11)]

theorem boundg590 : Universal (edge g590) 16 :=
  combine_pieces g590 g582 g500 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @boundg582) (by exact @boundg500) (by decide) (by decide)

def g588p6 : Rule (edge g588) :=
  labelled_rule g588 g1 g590 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg590) (by decide) (by decide)

theorem case125394306 : Universal (edge g588) 30 :=
  PortOrder.balanced ([g588p0, g588p6] : List (Rule (edge g588))).get a32 (by decide) (by decide)

noncomputable def roles125394306 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def record125394306 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g500 g580 g1) p)) ((PortOrder.four 0 4 11 0) p)) : PortOrder.Rule (edge g588) :=
  PortOrder.labelled g588 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0) (PortOrder.forests g1 g500 g580 g1) body roles125394306 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g588.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g500 g580 g1) p)) (roles125394306 e.1) (roles125394306 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry125394306 : PortOrder.Entry where
  id := "c16-125394306"
  tree := g588
  left := 11
  right := 0
  size := (PortOrder.four 0 4 10 0)
  budget := (PortOrder.four 0 4 11 0)
  pieces := (PortOrder.forests g1 g500 g580 g1)
  marked := fun body => PortOrder.on_balanced_arc (record125394306 body) 11 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 11 0) p ≤ 14; decide)
  universal := by exact @case125394306

def g591 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (11,15), (13,12), (14,12)]

def g592 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (5,6), (7,6), (7,8), (9,6)]

theorem boundg592 : Universal (edge g592) 13 :=
  combine_pieces g592 g556 g33 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 8 (by exact @boundg556) (by exact @boundg33) (by decide) (by decide)

noncomputable def a33roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a33 : PortOrder.Rule (edge g591) :=
  PortOrder.labelled g591 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g554 g592 g1) (PortOrder.four_bounds g1 g554 g592 g1 (by exact @boundg1) (by exact @boundg554) (by exact @boundg592) (by exact @boundg1))
    a33roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g591.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g554 g592 g1) p)) (a33roles e.1) (a33roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked125432633 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 11=x ∧ f 0=y ∧ ∀ u v,edge g591 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a33 11 0 rfl rfl (by decide) R ht x y xy dx dy

theorem case125432633 : Universal (edge g591) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g591))).get ([a33] : List (PortOrder.Rule (edge g591))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles125432633 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def record125432633 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g554 g592 g1) p)) ((PortOrder.four 0 4 11 0) p)) : PortOrder.Rule (edge g591) :=
  PortOrder.labelled g591 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0) (PortOrder.forests g1 g554 g592 g1) body roles125432633 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g591.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g554 g592 g1) p)) (roles125432633 e.1) (roles125432633 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry125432633 : PortOrder.Entry where
  id := "c16-125432633"
  tree := g591
  left := 11
  right := 0
  size := (PortOrder.four 0 4 10 0)
  budget := (PortOrder.four 0 4 11 0)
  pieces := (PortOrder.forests g1 g554 g592 g1)
  marked := fun body => PortOrder.on_balanced_arc (record125432633 body) 11 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 11 0) p ≤ 14; decide)
  universal := by exact @case125432633

def g593 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (11,12), (11,15), (13,12), (14,12)]

def g594 : Edges 4 := [(0,1), (0,3), (2,1)]

def g595 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (5,6), (5,9), (7,6), (8,6)]

theorem boundg594 : Universal (edge g594) 4 :=
  PortSmall.certified g594 [(0,1), (1,2), (2,3)] [(0,2), (0,3), (1,3)]
    [([0, 3, 2, 1]).get, ([0, 1, 3, 2]).get, ([1, 2, 0, 3]).get, ([2, 3, 1, 0]).get, ([3, 0, 2, 1]).get] (by decide) (by decide) (by decide)

def g596 : Edges 5 := [(0,1), (0,4), (2,1), (3,1)]

def g596p0 : Rule (edge g596) :=
  labelled_rule g596 g1 g554 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg1) (by exact @boundg554) (by decide) (by decide)

theorem boundg596 : Universal (edge g596) 8 :=
  by_window ([g596p0] : List (Rule (edge g596))).get 8 0 4 (by decide) (by decide)

theorem boundg595 : Universal (edge g595) 13 :=
  combine_pieces g595 g556 g596 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 8 (by exact @boundg556) (by exact @boundg596) (by decide) (by decide)

noncomputable def a34roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a34 : PortOrder.Rule (edge g593) :=
  PortOrder.labelled g593 (PortOrder.four 4 0 10 0) (PortOrder.four 4 0 13 0) (PortOrder.four 14 0 13 0)
    (PortOrder.forests g594 g1 g595 g1) (PortOrder.four_bounds g594 g1 g595 g1 (by exact @boundg594) (by exact @boundg1) (by exact @boundg595) (by exact @boundg1))
    a34roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g593.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g594 g1 g595 g1) p)) (a34roles e.1) (a34roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked125432669 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 6=x ∧ f 0=y ∧ ∀ u v,edge g593 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a34 6 0 rfl rfl (by decide) R ht x y xy dx dy

def g597 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,9), (8,7)]

def g598 : Edges 5 := [(1,0), (1,2), (1,4), (3,2)]

def g599 : Edges 4 := [(2,1)]

theorem boundg599 : Universal (edge g599) 4 :=
  combine_pieces g599 g37 g353 ([.inl 0, .inr 0, .inr 1, .inr 2]).get
    1 3 (by exact @boundg37) (by exact @boundg353) (by decide) (by decide)

def g598p1 : Rule (edge g598) :=
  labelled_rule g598 g1 g599 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg1) (by exact @boundg599) (by decide) (by decide)

theorem boundg598 : Universal (edge g598) 8 :=
  by_window ([g598p1] : List (Rule (edge g598))).get 8 0 4 (by decide) (by decide)

theorem boundg597 : Universal (edge g597) 13 :=
  combine_pieces g597 g556 g598 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 8 (by exact @boundg556) (by exact @boundg598) (by decide) (by decide)

noncomputable def a35roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a35 : PortOrder.Rule (edge g593) :=
  PortOrder.labelled g593 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g554 g597 g1) (PortOrder.four_bounds g1 g554 g597 g1 (by exact @boundg1) (by exact @boundg554) (by exact @boundg597) (by exact @boundg1))
    a35roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g593.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g554 g597 g1) p)) (a35roles e.1) (a35roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case125432669 : Universal (edge g593) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g593))).get ([a34, a35] : List (PortOrder.Rule (edge g593))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles125432669 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def record125432669 (body : ∀ p,Universal (edge ((PortOrder.forests g594 g1 g595 g1) p)) ((PortOrder.four 4 0 11 0) p)) : PortOrder.Rule (edge g593) :=
  PortOrder.labelled g593 (PortOrder.four 4 0 10 0) (PortOrder.four 4 0 11 0) (PortOrder.four 14 0 11 0) (PortOrder.forests g594 g1 g595 g1) body roles125432669 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g593.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g594 g1 g595 g1) p)) (roles125432669 e.1) (roles125432669 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry125432669 : PortOrder.Entry where
  id := "c16-125432669"
  tree := g593
  left := 6
  right := 0
  size := (PortOrder.four 4 0 10 0)
  budget := (PortOrder.four 4 0 11 0)
  pieces := (PortOrder.forests g594 g1 g595 g1)
  marked := fun body => PortOrder.on_balanced_arc (record125432669 body) 6 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 14 0 11 0) p ≤ 14; decide)
  universal := by exact @case125432669

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch
