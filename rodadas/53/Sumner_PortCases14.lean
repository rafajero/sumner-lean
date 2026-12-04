import Sumner_PortCases13

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem case320113268 : Universal (edge g743) 30 :=
  PortOrder.balanced ([g743p0, g743p1] : List (Rule (edge g743))).get a64 (by decide) (by decide)

noncomputable def roles320113268 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def record320113268 (body : ∀ p,Universal (edge ((PortOrder.forests g44 g1 g740 g1) p)) ((PortOrder.four 2 0 13 0) p)) : PortOrder.Rule (edge g743) :=
  PortOrder.labelled g743 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 13 0) (PortOrder.four 14 0 13 0) (PortOrder.forests g44 g1 g740 g1) body roles320113268 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g743.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g44 g1 g740 g1) p)) (roles320113268 e.1) (roles320113268 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry320113268 : PortOrder.Entry where
  id := "c16-320113268"
  tree := g743
  left := 9
  right := 0
  size := (PortOrder.four 2 0 12 0)
  budget := (PortOrder.four 2 0 13 0)
  pieces := (PortOrder.forests g44 g1 g740 g1)
  marked := fun body => PortOrder.on_balanced_arc (record320113268 body) 9 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 14 0 13 0) p ≤ 14; decide)
  universal := by exact @case320113268

def g746 : Edges 16 := [(1,0), (1,2), (1,6), (3,2), (3,4), (3,5), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (12,15)]

def g747 : Edges 12 := [(0,1), (0,5), (2,1), (2,3), (2,4), (6,5), (7,5), (8,9), (8,10), (8,11)]

theorem boundg747 : Universal (edge g747) 14 :=
  combine_pieces g747 g725 g77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    14 6 (by exact @boundg725) (by exact @boundg77) (by decide) (by decide)

noncomputable def a65roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a65 : PortOrder.Rule (edge g746) :=
  PortOrder.labelled g746 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g7 g747 g1) (PortOrder.four_bounds g1 g7 g747 g1 (by exact @boundg1) (by exact @boundg7) (by exact @boundg747) (by exact @boundg1))
    a65roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g746.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g7 g747 g1) p)) (a65roles e.1) (a65roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked320113304 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 9=x ∧ f 0=y ∧ ∀ u v,edge g746 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a65 9 0 rfl rfl (by decide) R ht x y xy dx dy

def g748 : Edges 15 := [(0,1), (0,5), (2,1), (2,3), (2,4), (6,5), (7,5), (8,9), (10,9), (11,12), (11,13), (11,14)]

theorem boundg748 : Universal (edge g748) 16 :=
  combine_pieces g748 g725 g666 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 8 (by exact @boundg725) (by exact @boundg666) (by decide) (by decide)

def g746p0 : Rule (edge g746) :=
  labelled_rule g746 g748 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg748) (by exact @boundg1) (by decide) (by decide)

def g749 : Edges 15 := [(2,1), (2,3), (2,4), (6,5), (7,5), (8,0), (8,9), (10,9), (11,0), (11,12), (11,13), (11,14)]

theorem boundg749 : Universal (edge g749) 16 :=
  combine_pieces g749 g668 g723 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @boundg668) (by exact @boundg723) (by decide) (by decide)

def g746p1 : Rule (edge g746) :=
  labelled_rule g746 g1 g749 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg749) (by decide) (by decide)

theorem case320113304 : Universal (edge g746) 30 :=
  PortOrder.balanced ([g746p0, g746p1] : List (Rule (edge g746))).get a65 (by decide) (by decide)

noncomputable def roles320113304 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def record320113304 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g7 g747 g1) p)) ((PortOrder.four 0 2 13 0) p)) : PortOrder.Rule (edge g746) :=
  PortOrder.labelled g746 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0) (PortOrder.forests g1 g7 g747 g1) body roles320113304 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g746.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g7 g747 g1) p)) (roles320113304 e.1) (roles320113304 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry320113304 : PortOrder.Entry where
  id := "c16-320113304"
  tree := g746
  left := 9
  right := 0
  size := (PortOrder.four 0 2 12 0)
  budget := (PortOrder.four 0 2 13 0)
  pieces := (PortOrder.forests g1 g7 g747 g1)
  marked := fun body => PortOrder.on_balanced_arc (record320113304 body) 9 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 13 0) p ≤ 14; decide)
  universal := by exact @case320113304

def g750 : Edges 16 := [(1,0), (1,2), (1,6), (3,2), (3,4), (3,5), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (12,15)]

noncomputable def a66roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a66 : PortOrder.Rule (edge g750) :=
  PortOrder.labelled g750 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g44 g1 g747 g1) (PortOrder.four_bounds g44 g1 g747 g1 (by exact @boundg44) (by exact @boundg1) (by exact @boundg747) (by exact @boundg1))
    a66roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g750.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g44 g1 g747 g1) p)) (a66roles e.1) (a66roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked320113308 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 9=x ∧ f 0=y ∧ ∀ u v,edge g750 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a66 9 0 rfl rfl (by decide) R ht x y xy dx dy

def g751 : Edges 15 := [(0,1), (0,5), (2,1), (2,3), (2,4), (6,5), (7,5), (9,8), (9,10), (11,12), (11,13), (11,14)]

theorem boundg751 : Universal (edge g751) 16 :=
  combine_pieces g751 g725 g672 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 8 (by exact @boundg725) (by exact @boundg672) (by decide) (by decide)

def g750p0 : Rule (edge g750) :=
  labelled_rule g750 g751 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg751) (by exact @boundg1) (by decide) (by decide)

def g752 : Edges 15 := [(2,1), (2,3), (2,4), (6,5), (7,5), (8,0), (9,8), (9,10), (11,0), (11,12), (11,13), (11,14)]

theorem boundg752 : Universal (edge g752) 16 :=
  combine_pieces g752 g674 g723 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @boundg674) (by exact @boundg723) (by decide) (by decide)

def g750p1 : Rule (edge g750) :=
  labelled_rule g750 g1 g752 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg752) (by decide) (by decide)

theorem case320113308 : Universal (edge g750) 30 :=
  PortOrder.balanced ([g750p0, g750p1] : List (Rule (edge g750))).get a66 (by decide) (by decide)

noncomputable def roles320113308 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def record320113308 (body : ∀ p,Universal (edge ((PortOrder.forests g44 g1 g747 g1) p)) ((PortOrder.four 2 0 13 0) p)) : PortOrder.Rule (edge g750) :=
  PortOrder.labelled g750 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 13 0) (PortOrder.four 14 0 13 0) (PortOrder.forests g44 g1 g747 g1) body roles320113308 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g750.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g44 g1 g747 g1) p)) (roles320113308 e.1) (roles320113308 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry320113308 : PortOrder.Entry where
  id := "c16-320113308"
  tree := g750
  left := 9
  right := 0
  size := (PortOrder.four 2 0 12 0)
  budget := (PortOrder.four 2 0 13 0)
  pieces := (PortOrder.forests g44 g1 g747 g1)
  marked := fun body => PortOrder.on_balanced_arc (record320113308 body) 9 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 14 0 13 0) p ≤ 14; decide)
  universal := by exact @case320113308

def g753 : Edges 16 := [(0,1), (2,1), (3,2), (4,3), (5,2), (6,2), (7,1), (8,7), (9,8), (10,7), (11,7), (12,0), (12,13), (14,13), (14,15)]

def g754 : Edges 10 := [(2,1), (3,2), (4,1), (5,1), (6,0), (6,7), (8,7), (8,9)]

theorem boundg754 : Universal (edge g754) 12 :=
  combine_pieces g754 g603 g499 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @boundg603) (by exact @boundg499) (by decide) (by decide)

noncomputable def a67roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 10 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 10)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a67 : PortOrder.Rule (edge g753) :=
  PortOrder.labelled g753 (PortOrder.four 4 0 10 0) (PortOrder.four 4 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g498 g1 g754 g1) (PortOrder.four_bounds g498 g1 g754 g1 (by exact @boundg498) (by exact @boundg1) (by exact @boundg754) (by exact @boundg1))
    a67roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g753.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g498 g1 g754 g1) p)) (a67roles e.1) (a67roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked324186650 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 7=x ∧ f 1=y ∧ ∀ u v,edge g753 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a67 7 1 rfl rfl (by decide) R ht x y xy dx dy

def g755 : Edges 15 := [(2,1), (3,2), (4,1), (5,1), (7,6), (8,7), (9,6), (10,6), (11,0), (11,12), (13,12), (13,14)]

def g756 : Edges 10 := [(1,0), (2,1), (3,0), (4,0), (6,5), (7,6), (8,5), (9,5)]

theorem boundg756 : Universal (edge g756) 12 :=
  combine_pieces g756 g499 g499 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    7 7 (by exact @boundg499) (by exact @boundg499) (by decide) (by decide)

theorem boundg755 : Universal (edge g755) 17 :=
  combine_pieces g755 g603 g756 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @boundg603) (by exact @boundg756) (by decide) (by decide)

def g753p1 : Rule (edge g753) :=
  labelled_rule g753 g755 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg755) (by exact @boundg1) (by decide) (by decide)

def g757 : Edges 15 := [(0,1), (2,1), (3,2), (4,3), (5,2), (6,2), (7,1), (8,7), (9,8), (10,7), (11,7), (13,12), (13,14)]

def g758 : Edges 12 := [(0,1), (2,1), (3,2), (4,3), (5,2), (6,2), (7,1), (8,7), (9,8), (10,7), (11,7)]

def g759 : Edges 7 := [(0,1), (2,1), (3,2), (4,3), (5,2), (6,2)]

def g759p2 : Rule (edge g759) :=
  labelled_rule g759 g498 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg498) (by exact @boundg44) (by decide) (by decide)

def g760 : Edges 5 := [(0,1), (2,1), (3,2), (4,2)]

theorem boundg760 : Universal (edge g760) 5 :=
  PortSmall.certified g760 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 4, 2, 3]).get, ([0, 3, 2, 1, 4]).get, ([0, 4, 3, 1, 2]).get, ([2, 4, 1, 0, 3]).get, ([4, 2, 1, 0, 3]).get, ([4, 0, 3, 1, 2]).get, ([1, 4, 3, 0, 2]).get] (by decide) (by decide) (by decide)

def g759p3 : Rule (edge g759) :=
  labelled_rule g759 g37 g760 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg37) (by exact @boundg760) (by decide) (by decide)

theorem boundg759 : Universal (edge g759) 9 :=
  by_window ([g759p2, g759p3] : List (Rule (edge g759))).get 9 1 2 (by decide) (by decide)

def g758p2 : Rule (edge g758) :=
  labelled_rule g758 g498 g759 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 9 (by exact @boundg498) (by exact @boundg759) (by decide) (by decide)

def g761 : Edges 11 := [(0,1), (2,1), (3,2), (4,3), (5,2), (6,1), (7,6), (8,7), (9,6), (10,6)]

def g762 : Edges 6 := [(0,1), (2,1), (3,2), (4,3), (5,2)]

def g762p2 : Rule (edge g762) :=
  labelled_rule g762 g353 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 2 (by exact @boundg353) (by exact @boundg44) (by decide) (by decide)

def g763 : Edges 4 := [(0,1), (2,1), (3,2)]

def g763p0 : Rule (edge g763) :=
  labelled_rule g763 g1 g193 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    0 3 (by exact @boundg1) (by exact @boundg193) (by decide) (by decide)

def g763p2 : Rule (edge g763) :=
  labelled_rule g763 g37 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0]).get
    1 2 (by exact @boundg37) (by exact @boundg44) (by decide) (by decide)

theorem boundg763 : Universal (edge g763) 4 :=
  by_window ([g763p0, g763p2] : List (Rule (edge g763))).get 4 0 2 (by decide) (by decide)

def g762p3 : Rule (edge g762) :=
  labelled_rule g762 g37 g763 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg37) (by exact @boundg763) (by decide) (by decide)

theorem boundg762 : Universal (edge g762) 7 :=
  by_window ([g762p2, g762p3] : List (Rule (edge g762))).get 7 1 2 (by decide) (by decide)

def g761p6 : Rule (edge g761) :=
  labelled_rule g761 g498 g762 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 7 (by exact @boundg498) (by exact @boundg762) (by decide) (by decide)

def g764 : Edges 9 := [(0,1), (2,1), (3,2), (4,3), (5,2), (6,1), (7,6), (8,6)]

def g764p2 : Rule (edge g764) :=
  labelled_rule g764 g353 g760 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg353) (by exact @boundg760) (by decide) (by decide)

def g765 : Edges 7 := [(0,1), (2,1), (3,2), (4,1), (5,4), (6,4)]

def g765p2 : Rule (edge g765) :=
  labelled_rule g765 g37 g760 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg37) (by exact @boundg760) (by decide) (by decide)

def g766 : Edges 6 := [(1,0), (2,1), (3,0), (4,3), (5,3)]

def g766p2 : Rule (edge g766) :=
  labelled_rule g766 g1 g710 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg710) (by decide) (by decide)

def g766p3 : Rule (edge g766) :=
  labelled_rule g766 g9 g193 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 3 (by exact @boundg9) (by exact @boundg193) (by decide) (by decide)

theorem boundg766 : Universal (edge g766) 7 :=
  by_window ([g766p2, g766p3] : List (Rule (edge g766))).get 7 0 3 (by decide) (by decide)

def g765p0 : Rule (edge g765) :=
  labelled_rule g765 g1 g766 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg1) (by exact @boundg766) (by decide) (by decide)

def g765p4 : Rule (edge g765) :=
  labelled_rule g765 g9 g763 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg763) (by decide) (by decide)

theorem boundg765 : Universal (edge g765) 8 :=
  by_window ([g765p2, g765p0, g765p4] : List (Rule (edge g765))).get 8 0 4 (by decide) (by decide)

def g764p3 : Rule (edge g764) :=
  labelled_rule g764 g37 g765 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 8 (by exact @boundg37) (by exact @boundg765) (by decide) (by decide)

theorem boundg764 : Universal (edge g764) 11 :=
  by_window ([g764p2, g764p3] : List (Rule (edge g764))).get 11 1 5 (by decide) (by decide)

def g761p7 : Rule (edge g761) :=
  labelled_rule g761 g37 g764 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inr (.inl 7), .inr (.inl 8)]).get
    1 11 (by exact @boundg37) (by exact @boundg764) (by decide) (by decide)

def g767 : Edges 10 := [(1,0), (2,1), (3,2), (4,1), (5,0), (6,5), (7,6), (8,5), (9,5)]

def g768 : Edges 5 := [(1,0), (2,1), (3,2), (4,1)]

theorem boundg768 : Universal (edge g768) 5 :=
  PortSmall.certified g768 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([2, 1, 4, 3, 0]).get, ([0, 4, 3, 2, 1]).get, ([2, 4, 1, 0, 3]).get, ([4, 1, 3, 2, 0]).get, ([4, 3, 1, 0, 2]).get] (by decide) (by decide) (by decide)

def g767p5 : Rule (edge g767) :=
  labelled_rule g767 g498 g768 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 5 (by exact @boundg498) (by exact @boundg768) (by decide) (by decide)

def g769 : Edges 8 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,3), (7,3)]

def g770 : Edges 7 := [(1,0), (3,2), (4,3), (5,2), (6,2)]

theorem boundg770 : Universal (edge g770) 7 :=
  combine_pieces g770 g499 g7 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 2 (by exact @boundg499) (by exact @boundg7) (by decide) (by decide)

def g769p0 : Rule (edge g769) :=
  labelled_rule g769 g770 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg770) (by exact @boundg1) (by decide) (by decide)

def g769p3 : Rule (edge g769) :=
  labelled_rule g769 g498 g193 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg498) (by exact @boundg193) (by decide) (by decide)

theorem boundg769 : Universal (edge g769) 10 :=
  by_window ([g769p0, g769p3] : List (Rule (edge g769))).get 10 4 0 (by decide) (by decide)

def g767p2 : Rule (edge g767) :=
  labelled_rule g767 g37 g769 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 10 (by exact @boundg37) (by exact @boundg769) (by decide) (by decide)

def g771 : Edges 6 := [(1,0), (2,1), (3,2), (4,1), (5,1)]

def g771p1 : Rule (edge g771) :=
  labelled_rule g771 g498 g37 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 1 (by exact @boundg498) (by exact @boundg37) (by decide) (by decide)

def g771p0 : Rule (edge g771) :=
  labelled_rule g771 g499 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 0 (by exact @boundg499) (by exact @boundg1) (by decide) (by decide)

theorem boundg771 : Universal (edge g771) 8 :=
  by_window ([g771p1, g771p0] : List (Rule (edge g771))).get 8 4 0 (by decide) (by decide)

def g767p1 : Rule (edge g767) :=
  labelled_rule g767 g353 g771 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @boundg353) (by exact @boundg771) (by decide) (by decide)

theorem boundg767 : Universal (edge g767) 13 :=
  by_window ([g767p5, g767p2, g767p1] : List (Rule (edge g767))).get 13 1 5 (by decide) (by decide)

def g761p0 : Rule (edge g761) :=
  labelled_rule g761 g1 g767 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg1) (by exact @boundg767) (by decide) (by decide)

def g761p2 : Rule (edge g761) :=
  labelled_rule g761 g353 g759 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 9 (by exact @boundg353) (by exact @boundg759) (by decide) (by decide)

theorem boundg761 : Universal (edge g761) 14 :=
  by_window ([g761p6, g761p7, g761p0, g761p2] : List (Rule (edge g761))).get 14 0 7 (by decide) (by decide)

def g758p5 : Rule (edge g758) :=
  labelled_rule g758 g1 g761 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg1) (by exact @boundg761) (by decide) (by decide)

theorem boundg758 : Universal (edge g758) 18 :=
  by_window ([g758p2, g758p5] : List (Rule (edge g758))).get 18 0 9 (by decide) (by decide)

theorem boundg757 : Universal (edge g757) 18 :=
  combine_pieces g757 g758 g605 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    18 4 (by exact @boundg758) (by exact @boundg605) (by decide) (by decide)

def g753p12 : Rule (edge g753) :=
  labelled_rule g753 g1 g757 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg1) (by exact @boundg757) (by decide) (by decide)

def g772 : Edges 11 := [(1,0), (2,1), (3,2), (4,1), (5,1), (6,0), (7,6), (8,7), (9,6), (10,6)]

def g772p1 : Rule (edge g772) :=
  labelled_rule g772 g498 g771 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @boundg498) (by exact @boundg771) (by decide) (by decide)

def g773 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,5), (7,4), (8,4)]

def g773p4 : Rule (edge g773) :=
  labelled_rule g773 g498 g252 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 5 (by exact @boundg498) (by exact @boundg252) (by decide) (by decide)

def g773p1 : Rule (edge g773) :=
  labelled_rule g773 g9 g771 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 8 (by exact @boundg9) (by exact @boundg771) (by decide) (by decide)

def g773p2 : Rule (edge g773) :=
  labelled_rule g773 g1 g769 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg769) (by decide) (by decide)

theorem boundg773 : Universal (edge g773) 12 :=
  by_window ([g773p4, g773p1, g773p2] : List (Rule (edge g773))).get 12 0 5 (by decide) (by decide)

def g772p2 : Rule (edge g772) :=
  labelled_rule g772 g37 g773 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 12 (by exact @boundg37) (by exact @boundg773) (by decide) (by decide)

def g774 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,6), (8,5), (9,5)]

def g774p1 : Rule (edge g774) :=
  labelled_rule g774 g25 g771 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @boundg25) (by exact @boundg771) (by decide) (by decide)

def g774p2 : Rule (edge g774) :=
  labelled_rule g774 g1 g773 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg1) (by exact @boundg773) (by decide) (by decide)

def g774p5 : Rule (edge g774) :=
  labelled_rule g774 g498 g284 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 7 (by exact @boundg498) (by exact @boundg284) (by decide) (by decide)

def g775 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5)]

def g775p1 : Rule (edge g775) :=
  labelled_rule g775 g25 g252 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 5 (by exact @boundg25) (by exact @boundg252) (by decide) (by decide)

def g776 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5)]

def g777 : Edges 6 := [(1,0), (2,0), (3,0), (5,4)]

theorem boundg777 : Universal (edge g777) 6 :=
  combine_pieces g777 g120 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1]).get
    6 2 (by exact @boundg120) (by exact @boundg7) (by decide) (by decide)

def g776p0 : Rule (edge g776) :=
  labelled_rule g776 g777 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg777) (by exact @boundg1) (by decide) (by decide)

def g776p1 : Rule (edge g776) :=
  labelled_rule g776 g25 g193 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2)]).get
    3 3 (by exact @boundg25) (by exact @boundg193) (by decide) (by decide)

theorem boundg776 : Universal (edge g776) 9 :=
  by_window ([g776p0, g776p1] : List (Rule (edge g776))).get 9 3 0 (by decide) (by decide)

def g775p6 : Rule (edge g775) :=
  labelled_rule g775 g1 g776 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 9 (by exact @boundg1) (by exact @boundg776) (by decide) (by decide)

def g775p5 : Rule (edge g775) :=
  labelled_rule g775 g9 g284 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 7 (by exact @boundg9) (by exact @boundg284) (by decide) (by decide)

theorem boundg775 : Universal (edge g775) 11 :=
  by_window ([g775p1, g775p6, g775p5] : List (Rule (edge g775))).get 11 0 5 (by decide) (by decide)

def g774p6 : Rule (edge g774) :=
  labelled_rule g774 g37 g775 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inr (.inl 6), .inr (.inl 7)]).get
    1 11 (by exact @boundg37) (by exact @boundg775) (by decide) (by decide)

theorem boundg774 : Universal (edge g774) 14 :=
  by_window ([g774p1, g774p2, g774p5, g774p6] : List (Rule (edge g774))).get 14 0 7 (by decide) (by decide)

def g772p3 : Rule (edge g772) :=
  labelled_rule g772 g1 g774 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg1) (by exact @boundg774) (by decide) (by decide)

theorem boundg772 : Universal (edge g772) 16 :=
  by_window ([g772p1, g772p2, g772p3] : List (Rule (edge g772))).get 16 0 8 (by decide) (by decide)

def g753p0 : Rule (edge g753) :=
  labelled_rule g753 g601 g772 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 16 (by exact @boundg601) (by exact @boundg772) (by decide) (by decide)

theorem case324186650 : Universal (edge g753) 30 :=
  PortOrder.by_crossing ([g753p1, g753p12, g753p0] : List (Rule (edge g753))).get ([a67] : List (PortOrder.Rule (edge g753))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles324186650 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 10 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 10)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def record324186650 (body : ∀ p,Universal (edge ((PortOrder.forests g498 g1 g754 g1) p)) ((PortOrder.four 4 0 11 0) p)) : PortOrder.Rule (edge g753) :=
  PortOrder.labelled g753 (PortOrder.four 4 0 10 0) (PortOrder.four 4 0 11 0) (PortOrder.four 14 0 11 0) (PortOrder.forests g498 g1 g754 g1) body roles324186650 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g753.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g498 g1 g754 g1) p)) (roles324186650 e.1) (roles324186650 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry324186650 : PortOrder.Entry where
  id := "c16-324186650"
  tree := g753
  left := 7
  right := 1
  size := (PortOrder.four 4 0 10 0)
  budget := (PortOrder.four 4 0 11 0)
  pieces := (PortOrder.forests g498 g1 g754 g1)
  marked := fun body => PortOrder.on_balanced_arc (record324186650 body) 7 1 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 14 0 11 0) p ≤ 14; decide)
  universal := by exact @case324186650

def g778 : Edges 16 := [(0,1), (0,9), (0,12), (2,1), (2,3), (4,3), (5,1), (5,6), (5,7), (5,8), (10,9), (10,11), (13,12), (14,12), (15,12)]

def g779 : Edges 12 := [(1,0), (1,2), (3,2), (4,0), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8)]

theorem boundg779 : Universal (edge g779) 14 :=
  combine_pieces g779 g668 g120 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    14 6 (by exact @boundg668) (by exact @boundg120) (by decide) (by decide)

noncomputable def a68roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 2 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

noncomputable def a68 : PortOrder.Rule (edge g778) :=
  PortOrder.labelled g778 (PortOrder.four 0 12 2 0) (PortOrder.four 0 14 2 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g779 g44 g1) (PortOrder.four_bounds g1 g779 g44 g1 (by exact @boundg1) (by exact @boundg779) (by exact @boundg44) (by exact @boundg1))
    a68roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g778.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g779 g44 g1) p)) (a68roles e.1) (a68roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked326495930 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 9=y ∧ ∀ u v,edge g778 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a68 0 9 rfl rfl (by decide) R ht x y xy dx dy

def g780 : Edges 15 := [(1,0), (1,2), (3,2), (4,0), (4,5), (4,6), (4,7), (9,8), (9,10), (12,11), (13,11), (14,11)]

def g781 : Edges 7 := [(1,0), (1,2), (4,3), (5,3), (6,3)]

theorem boundg781 : Universal (edge g781) 8 :=
  combine_pieces g781 g120 g605 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg120) (by exact @boundg605) (by decide) (by decide)

theorem boundg780 : Universal (edge g780) 16 :=
  combine_pieces g780 g668 g781 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 8 (by exact @boundg668) (by exact @boundg781) (by decide) (by decide)

def g778p0 : Rule (edge g778) :=
  labelled_rule g778 g1 g780 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg780) (by decide) (by decide)

def g782 : Edges 15 := [(0,8), (0,11), (1,2), (3,2), (4,5), (4,6), (4,7), (9,8), (9,10), (12,11), (13,11), (14,11)]

def g783 : Edges 8 := [(0,1), (0,4), (2,1), (2,3), (5,4), (6,4), (7,4)]

def g783p4 : Rule (edge g783) :=
  labelled_rule g783 g679 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg679) (by exact @boundg1) (by decide) (by decide)

theorem boundg783 : Universal (edge g783) 14 :=
  by_window ([g783p4] : List (Rule (edge g783))).get 14 7 0 (by decide) (by decide)

theorem boundg782 : Universal (edge g782) 16 :=
  combine_pieces g782 g783 g666 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @boundg783) (by exact @boundg666) (by decide) (by decide)

def g778p1 : Rule (edge g778) :=
  labelled_rule g778 g782 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg782) (by exact @boundg1) (by decide) (by decide)

theorem case326495930 : Universal (edge g778) 30 :=
  PortOrder.balanced ([g778p0, g778p1] : List (Rule (edge g778))).get a68 (by decide) (by decide)

noncomputable def roles326495930 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 2 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

noncomputable def record326495930 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g779 g44 g1) p)) ((PortOrder.four 0 13 2 0) p)) : PortOrder.Rule (edge g778) :=
  PortOrder.labelled g778 (PortOrder.four 0 12 2 0) (PortOrder.four 0 13 2 0) (PortOrder.four 0 13 14 0) (PortOrder.forests g1 g779 g44 g1) body roles326495930 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g778.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g779 g44 g1) p)) (roles326495930 e.1) (roles326495930 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry326495930 : PortOrder.Entry where
  id := "c16-326495930"
  tree := g778
  left := 0
  right := 9
  size := (PortOrder.four 0 12 2 0)
  budget := (PortOrder.four 0 13 2 0)
  pieces := (PortOrder.forests g1 g779 g44 g1)
  marked := fun body => PortOrder.on_balanced_arc (record326495930 body) 0 9 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 13 14 0) p ≤ 14; decide)
  universal := by exact @case326495930

def g784 : Edges 16 := [(0,1), (0,9), (0,12), (2,1), (3,2), (3,4), (5,1), (5,6), (5,7), (5,8), (9,10), (11,10), (13,12), (14,12), (15,12)]

def g785 : Edges 12 := [(1,0), (2,1), (2,3), (4,0), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8)]

theorem boundg785 : Universal (edge g785) 14 :=
  combine_pieces g785 g674 g120 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    14 6 (by exact @boundg674) (by exact @boundg120) (by decide) (by decide)

noncomputable def a69roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 0 2) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inl true, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

noncomputable def a69 : PortOrder.Rule (edge g784) :=
  PortOrder.labelled g784 (PortOrder.four 0 12 0 2) (PortOrder.four 0 14 0 2) (PortOrder.four 0 14 0 14)
    (PortOrder.forests g1 g785 g1 g7) (PortOrder.four_bounds g1 g785 g1 g7 (by exact @boundg1) (by exact @boundg785) (by exact @boundg1) (by exact @boundg7))
    a69roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g784.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g785 g1 g7) p)) (a69roles e.1) (a69roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked326495956 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 9=y ∧ ∀ u v,edge g784 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a69 0 9 rfl rfl (by decide) R ht x y xy dx dy

def g786 : Edges 15 := [(1,0), (2,1), (2,3), (4,0), (4,5), (4,6), (4,7), (8,9), (10,9), (12,11), (13,11), (14,11)]

def g787 : Edges 7 := [(0,1), (2,1), (4,3), (5,3), (6,3)]

theorem boundg787 : Universal (edge g787) 8 :=
  combine_pieces g787 g120 g543 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg120) (by exact @boundg543) (by decide) (by decide)

theorem boundg786 : Universal (edge g786) 16 :=
  combine_pieces g786 g674 g787 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 8 (by exact @boundg674) (by exact @boundg787) (by decide) (by decide)

def g784p0 : Rule (edge g784) :=
  labelled_rule g784 g1 g786 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg786) (by decide) (by decide)

def g788 : Edges 15 := [(0,8), (0,11), (2,1), (2,3), (4,5), (4,6), (4,7), (8,9), (10,9), (12,11), (13,11), (14,11)]

def g789 : Edges 8 := [(0,1), (0,4), (1,2), (3,2), (5,4), (6,4), (7,4)]

def g790 : Edges 7 := [(0,1), (1,2), (3,2)]

theorem boundg790 : Universal (edge g790) 7 :=
  combine_pieces g790 g734 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2]).get
    4 3 (by exact @boundg734) (by exact @boundg25) (by decide) (by decide)

def g789p4 : Rule (edge g789) :=
  labelled_rule g789 g790 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg790) (by exact @boundg1) (by decide) (by decide)

theorem boundg789 : Universal (edge g789) 14 :=
  by_window ([g789p4] : List (Rule (edge g789))).get 14 7 0 (by decide) (by decide)

theorem boundg788 : Universal (edge g788) 16 :=
  combine_pieces g788 g789 g672 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @boundg789) (by exact @boundg672) (by decide) (by decide)

def g784p1 : Rule (edge g784) :=
  labelled_rule g784 g788 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg788) (by exact @boundg1) (by decide) (by decide)

theorem case326495956 : Universal (edge g784) 30 :=
  PortOrder.balanced ([g784p0, g784p1] : List (Rule (edge g784))).get a69 (by decide) (by decide)

noncomputable def roles326495956 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 0 2) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inl true, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

noncomputable def record326495956 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g785 g1 g7) p)) ((PortOrder.four 0 13 0 2) p)) : PortOrder.Rule (edge g784) :=
  PortOrder.labelled g784 (PortOrder.four 0 12 0 2) (PortOrder.four 0 13 0 2) (PortOrder.four 0 13 0 14) (PortOrder.forests g1 g785 g1 g7) body roles326495956 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g784.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g785 g1 g7) p)) (roles326495956 e.1) (roles326495956 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry326495956 : PortOrder.Entry where
  id := "c16-326495956"
  tree := g784
  left := 0
  right := 9
  size := (PortOrder.four 0 12 0 2)
  budget := (PortOrder.four 0 13 0 2)
  pieces := (PortOrder.forests g1 g785 g1 g7)
  marked := fun body => PortOrder.on_balanced_arc (record326495956 body) 0 9 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 13 0 14) p ≤ 14; decide)
  universal := by exact @case326495956

def g791 : Edges 16 := [(0,1), (0,9), (0,12), (2,1), (3,2), (3,4), (5,1), (5,6), (5,7), (5,8), (10,9), (10,11), (13,12), (14,12), (15,12)]

noncomputable def a70roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 2 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

noncomputable def a70 : PortOrder.Rule (edge g791) :=
  PortOrder.labelled g791 (PortOrder.four 0 12 2 0) (PortOrder.four 0 14 2 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g785 g44 g1) (PortOrder.four_bounds g1 g785 g44 g1 (by exact @boundg1) (by exact @boundg785) (by exact @boundg44) (by exact @boundg1))
    a70roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g791.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g785 g44 g1) p)) (a70roles e.1) (a70roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked326495960 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 9=y ∧ ∀ u v,edge g791 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a70 0 9 rfl rfl (by decide) R ht x y xy dx dy

def g792 : Edges 15 := [(1,0), (2,1), (2,3), (4,0), (4,5), (4,6), (4,7), (9,8), (9,10), (12,11), (13,11), (14,11)]

theorem boundg792 : Universal (edge g792) 16 :=
  combine_pieces g792 g674 g781 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 8 (by exact @boundg674) (by exact @boundg781) (by decide) (by decide)

def g791p0 : Rule (edge g791) :=
  labelled_rule g791 g1 g792 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg792) (by decide) (by decide)

def g793 : Edges 15 := [(0,8), (0,11), (2,1), (2,3), (4,5), (4,6), (4,7), (9,8), (9,10), (12,11), (13,11), (14,11)]

theorem boundg793 : Universal (edge g793) 16 :=
  combine_pieces g793 g783 g672 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @boundg783) (by exact @boundg672) (by decide) (by decide)

def g791p1 : Rule (edge g791) :=
  labelled_rule g791 g793 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg793) (by exact @boundg1) (by decide) (by decide)

theorem case326495960 : Universal (edge g791) 30 :=
  PortOrder.balanced ([g791p0, g791p1] : List (Rule (edge g791))).get a70 (by decide) (by decide)

noncomputable def roles326495960 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 2 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch
