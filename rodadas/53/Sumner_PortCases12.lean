import Sumner_PortCases11

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem marked224619413 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 13=x ∧ f 0=y ∧ ∀ u v,edge g647 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a44 13 0 rfl rfl (by decide) R ht x y xy dx dy

def g651 : Edges 15 := [(0,1), (0,5), (2,1), (3,1), (4,1), (6,5), (7,5), (8,9), (10,9), (11,9), (12,13), (12,14)]

def g652 : Edges 7 := [(0,1), (2,1), (3,1), (4,5), (4,6)]

theorem boundg652 : Universal (edge g652) 8 :=
  combine_pieces g652 g22 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2]).get
    6 4 (by exact @boundg22) (by exact @boundg5) (by decide) (by decide)

theorem boundg651 : Universal (edge g651) 16 :=
  combine_pieces g651 g649 g652 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 8 (by exact @boundg649) (by exact @boundg652) (by decide) (by decide)

def g647p0 : Rule (edge g647) :=
  labelled_rule g647 g651 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg651) (by exact @boundg1) (by decide) (by decide)

def g653 : Edges 15 := [(2,1), (3,1), (4,1), (6,5), (7,5), (8,0), (8,9), (10,9), (11,9), (12,0), (12,13), (12,14)]

def g654 : Edges 8 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (5,7)]

def g655 : Edges 7 := [(1,0), (2,0), (3,0), (5,4), (6,4)]

noncomputable def a45roles : Fin 8 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 4)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a45 : PortOrder.Rule (edge g654) :=
  PortOrder.labelled g654 (PortOrder.four 0 4 2 0) (PortOrder.four 0 6 2 0) (PortOrder.four 0 6 6 0)
    (PortOrder.forests g1 g29 g9 g1) (PortOrder.four_bounds g1 g29 g9 g1 (by exact @boundg1) (by exact @boundg29) (by exact @boundg9) (by exact @boundg1))
    a45roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g654.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g29 g9 g1) p)) (a45roles e.1) (a45roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg654 : Universal (edge g654) 14 :=
  PortOrder.by_crossing ([] : List (Rule (edge g654))).get ([a45] : List (PortOrder.Rule (edge g654))).get 14 7 (by decide) (by decide) (by decide)

theorem boundg655 : Universal (edge g655) 8 :=
  combine_pieces g655 g120 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2]).get
    6 4 (by exact @boundg120) (by exact @boundg14) (by decide) (by decide)

theorem boundg653 : Universal (edge g653) 16 :=
  combine_pieces g653 g654 g655 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @boundg654) (by exact @boundg655) (by decide) (by decide)

def g647p1 : Rule (edge g647) :=
  labelled_rule g647 g1 g653 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg653) (by decide) (by decide)

theorem case224619413 : Universal (edge g647) 30 :=
  PortOrder.balanced ([g647p0, g647p1] : List (Rule (edge g647))).get a44 (by decide) (by decide)

noncomputable def roles224619413 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def record224619413 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g9 g648 g1) p)) ((PortOrder.four 0 2 13 0) p)) : PortOrder.Rule (edge g647) :=
  PortOrder.labelled g647 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0) (PortOrder.forests g1 g9 g648 g1) body roles224619413 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g647.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g648 g1) p)) (roles224619413 e.1) (roles224619413 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry224619413 : PortOrder.Entry where
  id := "c16-224619413"
  tree := g647
  left := 13
  right := 0
  size := (PortOrder.four 0 2 12 0)
  budget := (PortOrder.four 0 2 13 0)
  pieces := (PortOrder.forests g1 g9 g648 g1)
  marked := fun body => PortOrder.on_balanced_arc (record224619413 body) 13 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 13 0) p ≤ 14; decide)
  universal := by exact @case224619413

def g656 : Edges 16 := [(1,0), (1,2), (1,6), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (10,9), (10,11), (10,12), (13,0), (13,14), (13,15)]

def g657 : Edges 12 := [(0,1), (0,5), (2,1), (3,1), (4,1), (6,5), (7,5), (9,8), (9,10), (9,11)]

theorem boundg657 : Universal (edge g657) 14 :=
  combine_pieces g657 g649 g29 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    14 6 (by exact @boundg649) (by exact @boundg29) (by decide) (by decide)

noncomputable def a46roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a46 : PortOrder.Rule (edge g656) :=
  PortOrder.labelled g656 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g9 g657 g1) (PortOrder.four_bounds g1 g9 g657 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg657) (by exact @boundg1))
    a46roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g656.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g657 g1) p)) (a46roles e.1) (a46roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked224619416 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 13=x ∧ f 0=y ∧ ∀ u v,edge g656 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a46 13 0 rfl rfl (by decide) R ht x y xy dx dy

def g658 : Edges 15 := [(0,1), (0,5), (2,1), (3,1), (4,1), (6,5), (7,5), (9,8), (9,10), (9,11), (12,13), (12,14)]

def g659 : Edges 7 := [(1,0), (1,2), (1,3), (4,5), (4,6)]

theorem boundg659 : Universal (edge g659) 8 :=
  combine_pieces g659 g29 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2]).get
    6 4 (by exact @boundg29) (by exact @boundg5) (by decide) (by decide)

theorem boundg658 : Universal (edge g658) 16 :=
  combine_pieces g658 g649 g659 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 8 (by exact @boundg649) (by exact @boundg659) (by decide) (by decide)

def g656p0 : Rule (edge g656) :=
  labelled_rule g656 g658 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg658) (by exact @boundg1) (by decide) (by decide)

def g660 : Edges 15 := [(2,1), (3,1), (4,1), (6,5), (7,5), (8,0), (9,8), (9,10), (9,11), (12,0), (12,13), (12,14)]

def g661 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (5,7)]

def g662 : Edges 7 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg662 : Universal (edge g662) 7 :=
  combine_pieces g662 g559 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    7 2 (by exact @boundg559) (by exact @boundg9) (by decide) (by decide)

def g661p5 : Rule (edge g661) :=
  labelled_rule g661 g1 g662 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg662) (by decide) (by decide)

def g661p1 : Rule (edge g661) :=
  labelled_rule g661 g5 g29 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 6 (by exact @boundg5) (by exact @boundg29) (by decide) (by decide)

theorem boundg661 : Universal (edge g661) 12 :=
  by_window ([g661p5, g661p1] : List (Rule (edge g661))).get 12 0 6 (by decide) (by decide)

theorem boundg660 : Universal (edge g660) 16 :=
  combine_pieces g660 g661 g655 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg661) (by exact @boundg655) (by decide) (by decide)

def g656p1 : Rule (edge g656) :=
  labelled_rule g656 g1 g660 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg660) (by decide) (by decide)

theorem case224619416 : Universal (edge g656) 30 :=
  PortOrder.balanced ([g656p0, g656p1] : List (Rule (edge g656))).get a46 (by decide) (by decide)

noncomputable def roles224619416 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def record224619416 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g9 g657 g1) p)) ((PortOrder.four 0 2 13 0) p)) : PortOrder.Rule (edge g656) :=
  PortOrder.labelled g656 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0) (PortOrder.forests g1 g9 g657 g1) body roles224619416 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g656.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g657 g1) p)) (roles224619416 e.1) (roles224619416 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry224619416 : PortOrder.Entry where
  id := "c16-224619416"
  tree := g656
  left := 13
  right := 0
  size := (PortOrder.four 0 2 12 0)
  budget := (PortOrder.four 0 2 13 0)
  pieces := (PortOrder.forests g1 g9 g657 g1)
  marked := fun body => PortOrder.on_balanced_arc (record224619416 body) 13 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 13 0) p ≤ 14; decide)
  universal := by exact @case224619416

def g663 : Edges 16 := [(1,0), (1,2), (1,6), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (12,15)]

def g664 : Edges 12 := [(0,1), (0,5), (2,1), (3,1), (4,1), (6,5), (7,5), (8,9), (8,10), (8,11)]

theorem boundg664 : Universal (edge g664) 14 :=
  combine_pieces g664 g649 g77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    14 6 (by exact @boundg649) (by exact @boundg77) (by decide) (by decide)

noncomputable def a47roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a47 : PortOrder.Rule (edge g663) :=
  PortOrder.labelled g663 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g7 g664 g1) (PortOrder.four_bounds g1 g7 g664 g1 (by exact @boundg1) (by exact @boundg7) (by exact @boundg664) (by exact @boundg1))
    a47roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g663.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g7 g664 g1) p)) (a47roles e.1) (a47roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked224681309 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 9=x ∧ f 0=y ∧ ∀ u v,edge g663 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a47 9 0 rfl rfl (by decide) R ht x y xy dx dy

def g665 : Edges 15 := [(0,1), (0,5), (2,1), (3,1), (4,1), (6,5), (7,5), (8,9), (10,9), (11,12), (11,13), (11,14)]

def g666 : Edges 7 := [(0,1), (2,1), (3,4), (3,5), (3,6)]

theorem boundg666 : Universal (edge g666) 8 :=
  combine_pieces g666 g77 g543 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg77) (by exact @boundg543) (by decide) (by decide)

theorem boundg665 : Universal (edge g665) 16 :=
  combine_pieces g665 g649 g666 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 8 (by exact @boundg649) (by exact @boundg666) (by decide) (by decide)

def g663p0 : Rule (edge g663) :=
  labelled_rule g663 g665 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg665) (by exact @boundg1) (by decide) (by decide)

def g667 : Edges 15 := [(2,1), (3,1), (4,1), (6,5), (7,5), (8,0), (8,9), (10,9), (11,0), (11,12), (11,13), (11,14)]

def g668 : Edges 8 := [(1,0), (1,2), (3,2), (4,0), (4,5), (4,6), (4,7)]

def g669 : Edges 7 := [(1,0), (1,2), (3,2)]

theorem boundg669 : Universal (edge g669) 7 :=
  combine_pieces g669 g24 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2]).get
    4 3 (by exact @boundg24) (by exact @boundg25) (by decide) (by decide)

def g668p4 : Rule (edge g668) :=
  labelled_rule g668 g1 g669 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg669) (by decide) (by decide)

theorem boundg668 : Universal (edge g668) 14 :=
  by_window ([g668p4] : List (Rule (edge g668))).get 14 0 7 (by decide) (by decide)

theorem boundg667 : Universal (edge g667) 16 :=
  combine_pieces g667 g668 g655 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @boundg668) (by exact @boundg655) (by decide) (by decide)

def g663p1 : Rule (edge g663) :=
  labelled_rule g663 g1 g667 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg667) (by decide) (by decide)

theorem case224681309 : Universal (edge g663) 30 :=
  PortOrder.balanced ([g663p0, g663p1] : List (Rule (edge g663))).get a47 (by decide) (by decide)

noncomputable def roles224681309 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def record224681309 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g7 g664 g1) p)) ((PortOrder.four 0 2 13 0) p)) : PortOrder.Rule (edge g663) :=
  PortOrder.labelled g663 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0) (PortOrder.forests g1 g7 g664 g1) body roles224681309 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g663.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g7 g664 g1) p)) (roles224681309 e.1) (roles224681309 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry224681309 : PortOrder.Entry where
  id := "c16-224681309"
  tree := g663
  left := 9
  right := 0
  size := (PortOrder.four 0 2 12 0)
  budget := (PortOrder.four 0 2 13 0)
  pieces := (PortOrder.forests g1 g7 g664 g1)
  marked := fun body => PortOrder.on_balanced_arc (record224681309 body) 9 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 13 0) p ≤ 14; decide)
  universal := by exact @case224681309

def g670 : Edges 16 := [(1,0), (1,2), (1,6), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (12,15)]

noncomputable def a48roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a48 : PortOrder.Rule (edge g670) :=
  PortOrder.labelled g670 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g44 g1 g664 g1) (PortOrder.four_bounds g44 g1 g664 g1 (by exact @boundg44) (by exact @boundg1) (by exact @boundg664) (by exact @boundg1))
    a48roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g670.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g44 g1 g664 g1) p)) (a48roles e.1) (a48roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked224681313 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 9=x ∧ f 0=y ∧ ∀ u v,edge g670 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a48 9 0 rfl rfl (by decide) R ht x y xy dx dy

def g671 : Edges 15 := [(0,1), (0,5), (2,1), (3,1), (4,1), (6,5), (7,5), (9,8), (9,10), (11,12), (11,13), (11,14)]

def g672 : Edges 7 := [(1,0), (1,2), (3,4), (3,5), (3,6)]

theorem boundg672 : Universal (edge g672) 8 :=
  combine_pieces g672 g77 g605 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg77) (by exact @boundg605) (by decide) (by decide)

theorem boundg671 : Universal (edge g671) 16 :=
  combine_pieces g671 g649 g672 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 8 (by exact @boundg649) (by exact @boundg672) (by decide) (by decide)

def g670p0 : Rule (edge g670) :=
  labelled_rule g670 g671 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg671) (by exact @boundg1) (by decide) (by decide)

def g673 : Edges 15 := [(2,1), (3,1), (4,1), (6,5), (7,5), (8,0), (9,8), (9,10), (11,0), (11,12), (11,13), (11,14)]

def g674 : Edges 8 := [(1,0), (2,1), (2,3), (4,0), (4,5), (4,6), (4,7)]

def g675 : Edges 7 := [(1,0), (2,1), (2,3)]

theorem boundg675 : Universal (edge g675) 7 :=
  combine_pieces g675 g560 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2]).get
    4 3 (by exact @boundg560) (by exact @boundg25) (by decide) (by decide)

def g674p4 : Rule (edge g674) :=
  labelled_rule g674 g1 g675 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg675) (by decide) (by decide)

theorem boundg674 : Universal (edge g674) 14 :=
  by_window ([g674p4] : List (Rule (edge g674))).get 14 0 7 (by decide) (by decide)

theorem boundg673 : Universal (edge g673) 16 :=
  combine_pieces g673 g674 g655 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @boundg674) (by exact @boundg655) (by decide) (by decide)

def g670p1 : Rule (edge g670) :=
  labelled_rule g670 g1 g673 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg673) (by decide) (by decide)

theorem case224681313 : Universal (edge g670) 30 :=
  PortOrder.balanced ([g670p0, g670p1] : List (Rule (edge g670))).get a48 (by decide) (by decide)

noncomputable def roles224681313 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def record224681313 (body : ∀ p,Universal (edge ((PortOrder.forests g44 g1 g664 g1) p)) ((PortOrder.four 2 0 13 0) p)) : PortOrder.Rule (edge g670) :=
  PortOrder.labelled g670 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 13 0) (PortOrder.four 14 0 13 0) (PortOrder.forests g44 g1 g664 g1) body roles224681313 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g670.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g44 g1 g664 g1) p)) (roles224681313 e.1) (roles224681313 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry224681313 : PortOrder.Entry where
  id := "c16-224681313"
  tree := g670
  left := 9
  right := 0
  size := (PortOrder.four 2 0 12 0)
  budget := (PortOrder.four 2 0 13 0)
  pieces := (PortOrder.forests g44 g1 g664 g1)
  marked := fun body => PortOrder.on_balanced_arc (record224681313 body) 9 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 14 0 13 0) p ≤ 14; decide)
  universal := by exact @case224681313

def g676 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (11,10), (12,10), (13,8), (13,14), (13,15)]

def g677 : Edges 12 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9)]

def g678 : Edges 8 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7)]

def g679 : Edges 7 := [(0,1), (2,1), (2,3)]

theorem boundg679 : Universal (edge g679) 7 :=
  combine_pieces g679 g601 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2]).get
    4 3 (by exact @boundg601) (by exact @boundg25) (by decide) (by decide)

def g678p4 : Rule (edge g678) :=
  labelled_rule g678 g1 g679 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg679) (by decide) (by decide)

theorem boundg678 : Universal (edge g678) 14 :=
  by_window ([g678p4] : List (Rule (edge g678))).get 14 0 7 (by decide) (by decide)

theorem boundg677 : Universal (edge g677) 14 :=
  combine_pieces g677 g678 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    14 6 (by exact @boundg678) (by exact @boundg22) (by decide) (by decide)

noncomputable def a49roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a49 : PortOrder.Rule (edge g676) :=
  PortOrder.labelled g676 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g9 g677 g1) (PortOrder.four_bounds g1 g9 g677 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg677) (by exact @boundg1))
    a49roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g676.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g677 g1) p)) (a49roles e.1) (a49roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked303733016 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 13=x ∧ f 8=y ∧ ∀ u v,edge g676 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a49 13 8 rfl rfl (by decide) R ht x y xy dx dy

theorem case303733016 : Universal (edge g676) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g676))).get ([a49] : List (PortOrder.Rule (edge g676))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles303733016 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def record303733016 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g9 g677 g1) p)) ((PortOrder.four 0 2 13 0) p)) : PortOrder.Rule (edge g676) :=
  PortOrder.labelled g676 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0) (PortOrder.forests g1 g9 g677 g1) body roles303733016 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g676.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g677 g1) p)) (roles303733016 e.1) (roles303733016 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry303733016 : PortOrder.Entry where
  id := "c16-303733016"
  tree := g676
  left := 13
  right := 8
  size := (PortOrder.four 0 2 12 0)
  budget := (PortOrder.four 0 2 13 0)
  pieces := (PortOrder.forests g1 g9 g677 g1)
  marked := fun body => PortOrder.on_balanced_arc (record303733016 body) 13 8 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 13 0) p ≤ 14; decide)
  universal := by exact @case303733016

def g680 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (9,8), (10,9), (10,11), (10,12), (13,8), (13,14), (13,15)]

def g681 : Edges 12 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11)]

theorem boundg681 : Universal (edge g681) 14 :=
  combine_pieces g681 g678 g29 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    14 6 (by exact @boundg678) (by exact @boundg29) (by decide) (by decide)

noncomputable def a50roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a50 : PortOrder.Rule (edge g680) :=
  PortOrder.labelled g680 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g9 g681 g1) (PortOrder.four_bounds g1 g9 g681 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg681) (by exact @boundg1))
    a50roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g680.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g681 g1) p)) (a50roles e.1) (a50roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked303733019 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 13=x ∧ f 8=y ∧ ∀ u v,edge g680 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a50 13 8 rfl rfl (by decide) R ht x y xy dx dy

theorem case303733019 : Universal (edge g680) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g680))).get ([a50] : List (PortOrder.Rule (edge g680))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles303733019 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def record303733019 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g9 g681 g1) p)) ((PortOrder.four 0 2 13 0) p)) : PortOrder.Rule (edge g680) :=
  PortOrder.labelled g680 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0) (PortOrder.forests g1 g9 g681 g1) body roles303733019 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g680.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g681 g1) p)) (roles303733019 e.1) (roles303733019 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry303733019 : PortOrder.Entry where
  id := "c16-303733019"
  tree := g680
  left := 13
  right := 8
  size := (PortOrder.four 0 2 12 0)
  budget := (PortOrder.four 0 2 13 0)
  pieces := (PortOrder.forests g1 g9 g681 g1)
  marked := fun body => PortOrder.on_balanced_arc (record303733019 body) 13 8 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 13 0) p ≤ 14; decide)
  universal := by exact @case303733019

def g682 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (7,10), (11,0), (11,12), (13,12), (13,14), (15,12)]

def g683 : Edges 11 := [(1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (8,9), (10,7)]

theorem boundg683 : Universal (edge g683) 13 :=
  combine_pieces g683 g4 g77 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @boundg4) (by exact @boundg77) (by decide) (by decide)

noncomputable def a51roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a51 : PortOrder.Rule (edge g682) :=
  PortOrder.labelled g682 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g25 g683 g1) (PortOrder.four_bounds g1 g25 g683 g1 (by exact @boundg1) (by exact @boundg25) (by exact @boundg683) (by exact @boundg1))
    a51roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g682.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g25 g683 g1) p)) (a51roles e.1) (a51roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case313765118 : Universal (edge g682) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g682))).get ([a51] : List (PortOrder.Rule (edge g682))).get 30 15 (by decide) (by decide) (by decide)

def g684 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9)]

noncomputable def roles313765118 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def record313765118 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g8 g684 g1) p)) ((PortOrder.four 0 4 14 0) p)) : PortOrder.Rule (edge g682) :=
  PortOrder.labelled g682 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 14 14 0) (PortOrder.forests g1 g8 g684 g1) body roles313765118 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g682.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g8 g684 g1) p)) (roles313765118 e.1) (roles313765118 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry313765118 : PortOrder.Entry where
  id := "c16-313765118"
  tree := g682
  left := 11
  right := 0
  size := (PortOrder.four 0 4 10 0)
  budget := (PortOrder.four 0 4 14 0)
  pieces := (PortOrder.forests g1 g8 g684 g1)
  marked := fun body => PortOrder.on_balanced_arc (record313765118 body) 11 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 14 0) p ≤ 14; decide)
  universal := by exact @case313765118

def g685 : Edges 16 := [(0,1), (0,11), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (8,7), (9,7), (10,7), (12,11), (12,13), (14,11), (14,15)]

def g686 : Edges 11 := [(0,1), (0,6), (3,2), (4,2), (5,2), (7,6), (7,8), (9,6), (9,10)]

def g687 : Edges 7 := [(0,1), (0,2), (3,2), (3,4), (5,2), (5,6)]

def g688 : Edges 6 := [(0,1), (2,3), (4,5)]

theorem boundg688 : Universal (edge g688) 6 :=
  combine_pieces g688 g44 g43 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3]).get
    2 4 (by exact @boundg44) (by exact @boundg43) (by decide) (by decide)

def g687p2 : Rule (edge g687) :=
  labelled_rule g687 g688 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg688) (by exact @boundg1) (by decide) (by decide)

theorem boundg687 : Universal (edge g687) 12 :=
  by_window ([g687p2] : List (Rule (edge g687))).get 12 6 0 (by decide) (by decide)

theorem boundg686 : Universal (edge g686) 13 :=
  combine_pieces g686 g687 g120 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @boundg687) (by exact @boundg120) (by decide) (by decide)

noncomputable def a52roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩]).get

noncomputable def a52 : PortOrder.Rule (edge g685) :=
  PortOrder.labelled g685 (PortOrder.four 0 11 3 0) (PortOrder.four 0 13 3 0) (PortOrder.four 0 13 14 0)
    (PortOrder.forests g1 g686 g25 g1) (PortOrder.four_bounds g1 g686 g25 g1 (by exact @boundg1) (by exact @boundg686) (by exact @boundg25) (by exact @boundg1))
    a52roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g685.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g686 g25 g1) p)) (a52roles e.1) (a52roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case313775104 : Universal (edge g685) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g685))).get ([a52] : List (PortOrder.Rule (edge g685))).get 30 15 (by decide) (by decide) (by decide)

def g689 : Edges 10 := [(1,0), (1,2), (1,6), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6)]

noncomputable def roles313775104 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 10 4 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 10)⟩, .inr ⟨(false,true),(1 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 10)⟩, .inr ⟨(false,true),(5 : Fin 10)⟩, .inr ⟨(false,true),(6 : Fin 10)⟩, .inr ⟨(false,true),(7 : Fin 10)⟩, .inr ⟨(false,true),(8 : Fin 10)⟩, .inr ⟨(false,true),(9 : Fin 10)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩]).get

noncomputable def record313775104 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g689 g43 g1) p)) ((PortOrder.four 0 14 4 0) p)) : PortOrder.Rule (edge g685) :=
  PortOrder.labelled g685 (PortOrder.four 0 10 4 0) (PortOrder.four 0 14 4 0) (PortOrder.four 0 14 14 0) (PortOrder.forests g1 g689 g43 g1) body roles313775104 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g685.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g689 g43 g1) p)) (roles313775104 e.1) (roles313775104 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry313775104 : PortOrder.Entry where
  id := "c16-313775104"
  tree := g685
  left := 0
  right := 11
  size := (PortOrder.four 0 10 4 0)
  budget := (PortOrder.four 0 14 4 0)
  pieces := (PortOrder.forests g1 g689 g43 g1)
  marked := fun body => PortOrder.on_balanced_arc (record313775104 body) 0 11 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 14 0) p ≤ 14; decide)
  universal := by exact @case313775104

def g690 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (10,0), (10,11), (12,11), (12,13), (12,14), (12,15)]

def g691 : Edges 11 := [(1,0), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8), (7,9), (7,10)]

def g692 : Edges 8 := [(1,0), (2,0), (2,3), (4,3), (4,5), (4,6), (4,7)]

def g693 : Edges 7 := [(1,0), (2,0), (2,3)]

def g694 : Edges 4 := [(1,0), (2,0), (2,3)]

theorem boundg694 : Universal (edge g694) 4 :=
  PortSmall.certified g694 [(0,1), (1,2), (2,3)] [(0,2), (0,3), (1,3)]
    [([3, 2, 0, 1]).get, ([0, 2, 3, 1]).get, ([1, 3, 0, 2]).get, ([2, 0, 1, 3]).get, ([3, 1, 2, 0]).get] (by decide) (by decide) (by decide)

theorem boundg693 : Universal (edge g693) 7 :=
  combine_pieces g693 g694 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2]).get
    4 3 (by exact @boundg694) (by exact @boundg25) (by decide) (by decide)

def g692p4 : Rule (edge g692) :=
  labelled_rule g692 g1 g693 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg693) (by decide) (by decide)

theorem boundg692 : Universal (edge g692) 14 :=
  by_window ([g692p4] : List (Rule (edge g692))).get 14 0 7 (by decide) (by decide)

theorem boundg691 : Universal (edge g691) 14 :=
  combine_pieces g691 g692 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 4 (by exact @boundg692) (by exact @boundg5) (by decide) (by decide)

noncomputable def a53roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a53 : PortOrder.Rule (edge g690) :=
  PortOrder.labelled g690 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g25 g691 g1) (PortOrder.four_bounds g1 g25 g691 g1 (by exact @boundg1) (by exact @boundg25) (by exact @boundg691) (by exact @boundg1))
    a53roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g690.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g25 g691 g1) p)) (a53roles e.1) (a53roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked314065084 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 3=x ∧ f 2=y ∧ ∀ u v,edge g690 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a53 3 2 rfl rfl (by decide) R ht x y xy dx dy

theorem case314065084 : Universal (edge g690) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g690))).get ([a53] : List (PortOrder.Rule (edge g690))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles314065084 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def record314065084 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g25 g691 g1) p)) ((PortOrder.four 0 3 12 0) p)) : PortOrder.Rule (edge g690) :=
  PortOrder.labelled g690 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0) (PortOrder.forests g1 g25 g691 g1) body roles314065084 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g690.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g25 g691 g1) p)) (roles314065084 e.1) (roles314065084 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry314065084 : PortOrder.Entry where
  id := "c16-314065084"
  tree := g690
  left := 3
  right := 2
  size := (PortOrder.four 0 3 11 0)
  budget := (PortOrder.four 0 3 12 0)
  pieces := (PortOrder.forests g1 g25 g691 g1)
  marked := fun body => PortOrder.on_balanced_arc (record314065084 body) 3 2 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 12 0) p ≤ 14; decide)
  universal := by exact @case314065084

def g695 : Edges 16 := [(0,1), (0,10), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (8,7), (9,7), (11,10), (11,12), (11,13), (11,14), (15,10)]

def g696 : Edges 11 := [(0,1), (0,5), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9), (10,5)]

def g697 : Edges 8 := [(0,1), (0,2), (3,2), (3,4), (3,5), (3,6), (7,2)]

def g698 : Edges 7 := [(0,1), (0,2), (6,2)]

theorem boundg698 : Universal (edge g698) 7 :=
  combine_pieces g698 g16 g25 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3]).get
    4 3 (by exact @boundg16) (by exact @boundg25) (by decide) (by decide)

def g697p3 : Rule (edge g697) :=
  labelled_rule g697 g1 g698 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg698) (by decide) (by decide)

theorem boundg697 : Universal (edge g697) 14 :=
  by_window ([g697p3] : List (Rule (edge g697))).get 14 0 7 (by decide) (by decide)

theorem boundg696 : Universal (edge g696) 14 :=
  combine_pieces g696 g697 g14 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 4 (by exact @boundg697) (by exact @boundg14) (by decide) (by decide)

noncomputable def a54roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩]).get

noncomputable def a54 : PortOrder.Rule (edge g695) :=
  PortOrder.labelled g695 (PortOrder.four 0 11 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g696 g25 g1) (PortOrder.four_bounds g1 g696 g25 g1 (by exact @boundg1) (by exact @boundg696) (by exact @boundg25) (by exact @boundg1))
    a54roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g695.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g696 g25 g1) p)) (a54roles e.1) (a54roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked314128340 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 2=x ∧ f 3=y ∧ ∀ u v,edge g695 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a54 2 3 rfl rfl (by decide) R ht x y xy dx dy

theorem case314128340 : Universal (edge g695) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g695))).get ([a54] : List (PortOrder.Rule (edge g695))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles314128340 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩]).get

noncomputable def record314128340 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g696 g25 g1) p)) ((PortOrder.four 0 12 3 0) p)) : PortOrder.Rule (edge g695) :=
  PortOrder.labelled g695 (PortOrder.four 0 11 3 0) (PortOrder.four 0 12 3 0) (PortOrder.four 0 12 14 0) (PortOrder.forests g1 g696 g25 g1) body roles314128340 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g695.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g696 g25 g1) p)) (roles314128340 e.1) (roles314128340 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch
