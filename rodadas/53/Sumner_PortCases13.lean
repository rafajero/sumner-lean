import Sumner_PortCases12

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def entry314128340 : PortOrder.Entry where
  id := "c16-314128340"
  tree := g695
  left := 2
  right := 3
  size := (PortOrder.four 0 11 3 0)
  budget := (PortOrder.four 0 12 3 0)
  pieces := (PortOrder.forests g1 g696 g25 g1)
  marked := fun body => PortOrder.on_balanced_arc (record314128340 body) 2 3 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 12 14 0) p ≤ 14; decide)
  universal := by exact @case314128340

def g699 : Edges 16 := [(0,1), (0,10), (0,15), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (8,7), (9,7), (11,10), (11,12), (11,13), (11,14)]

def g700 : Edges 11 := [(0,1), (0,5), (0,10), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9)]

def g701 : Edges 8 := [(0,1), (0,2), (0,7), (3,2), (3,4), (3,5), (3,6)]

def g702 : Edges 7 := [(0,1), (0,2), (0,6)]

theorem boundg702 : Universal (edge g702) 7 :=
  combine_pieces g702 g77 g25 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3]).get
    6 3 (by exact @boundg77) (by exact @boundg25) (by decide) (by decide)

def g701p3 : Rule (edge g701) :=
  labelled_rule g701 g1 g702 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg702) (by decide) (by decide)

theorem boundg701 : Universal (edge g701) 14 :=
  by_window ([g701p3] : List (Rule (edge g701))).get 14 0 7 (by decide) (by decide)

theorem boundg700 : Universal (edge g700) 14 :=
  combine_pieces g700 g701 g14 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 4 (by exact @boundg701) (by exact @boundg14) (by decide) (by decide)

noncomputable def a55roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩]).get

noncomputable def a55 : PortOrder.Rule (edge g699) :=
  PortOrder.labelled g699 (PortOrder.four 0 11 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g700 g25 g1) (PortOrder.four_bounds g1 g700 g25 g1 (by exact @boundg1) (by exact @boundg700) (by exact @boundg25) (by exact @boundg1))
    a55roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g699.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g700 g25 g1) p)) (a55roles e.1) (a55roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked314131412 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 2=x ∧ f 3=y ∧ ∀ u v,edge g699 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a55 2 3 rfl rfl (by decide) R ht x y xy dx dy

theorem case314131412 : Universal (edge g699) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g699))).get ([a55] : List (PortOrder.Rule (edge g699))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles314131412 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩]).get

noncomputable def record314131412 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g700 g25 g1) p)) ((PortOrder.four 0 12 3 0) p)) : PortOrder.Rule (edge g699) :=
  PortOrder.labelled g699 (PortOrder.four 0 11 3 0) (PortOrder.four 0 12 3 0) (PortOrder.four 0 12 14 0) (PortOrder.forests g1 g700 g25 g1) body roles314131412 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g699.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g700 g25 g1) p)) (roles314131412 e.1) (roles314131412 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry314131412 : PortOrder.Entry where
  id := "c16-314131412"
  tree := g699
  left := 2
  right := 3
  size := (PortOrder.four 0 11 3 0)
  budget := (PortOrder.four 0 12 3 0)
  pieces := (PortOrder.forests g1 g700 g25 g1)
  marked := fun body => PortOrder.on_balanced_arc (record314131412 body) 2 3 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 12 14 0) p ≤ 14; decide)
  universal := by exact @case314131412

def g703 : Edges 16 := [(0,1), (0,10), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (9,7), (11,10), (11,12), (11,13), (11,14), (15,0)]

def g704 : Edges 8 := [(0,1), (2,1), (3,1), (4,1), (6,5), (7,5)]

theorem boundg704 : Universal (edge g704) 9 :=
  combine_pieces g704 g529 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    8 4 (by exact @boundg529) (by exact @boundg14) (by decide) (by decide)

noncomputable def a56roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 5 8 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a56 : PortOrder.Rule (edge g703) :=
  PortOrder.labelled g703 (PortOrder.four 1 5 8 0) (PortOrder.four 1 8 9 0) (PortOrder.four 14 8 14 0)
    (PortOrder.forests g37 g343 g704 g1) (PortOrder.four_bounds g37 g343 g704 g1 (by exact @boundg37) (by exact @boundg343) (by exact @boundg704) (by exact @boundg1))
    a56roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g703.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g343 g704 g1) p)) (a56roles e.1) (a56roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked314892748 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 1=y ∧ ∀ u v,edge g703 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a56 0 1 rfl rfl (by decide) R ht x y xy dx dy

noncomputable def middle110grade : Fin 16 → ℕ := ([0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle110 : PortOrder.Middle (edge g703) 30 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g703) middle110grade 30 14 16 {3}
    [(2,3,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (10,0,true,0), (8,7,false,0), (9,7,false,0), (11,10,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (15,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g703) (edge g37) middle110grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g705 : Edges 15 := [(0,9), (1,2), (3,2), (4,2), (5,2), (7,6), (8,6), (10,9), (10,11), (10,12), (10,13), (14,0)]

theorem boundg705 : Universal (edge g705) 16 :=
  combine_pieces g705 g623 g704 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 9 (by exact @boundg623) (by exact @boundg704) (by decide) (by decide)

def g703p1 : Rule (edge g703) :=
  labelled_rule g703 g705 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg705) (by exact @boundg1) (by decide) (by decide)

def g706 : Edges 14 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,6), (10,9), (10,11), (10,12), (10,13)]

def g707 : Edges 9 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,6)]

def g708 : Edges 9 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (6,8)]

noncomputable def middle111grade : Fin 9 → ℕ := ([0, 0, 0, 0, 0, 0, 7, 0, 0]).get

theorem middle111 : PortOrder.Middle (edge g708) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g708) middle111grade 15 6 7 {6}
    [(0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,6,true,0), (8,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g708) (edge g37) middle111grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g709 : Edges 8 := [(1,0), (5,0), (6,5), (7,5)]

def g710 : Edges 5 := [(1,0), (2,0), (3,2), (4,2)]

theorem boundg710 : Universal (edge g710) 5 :=
  PortSmall.certified g710 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 4, 2, 3]).get, ([2, 1, 4, 0, 3]).get, ([4, 1, 3, 0, 2]).get, ([0, 4, 3, 1, 2]).get, ([2, 4, 1, 0, 3]).get, ([4, 2, 1, 0, 3]).get, ([3, 0, 2, 1, 4]).get, ([4, 0, 3, 1, 2]).get] (by decide) (by decide) (by decide)

theorem boundg709 : Universal (edge g709) 8 :=
  combine_pieces g709 g710 g25 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg710) (by exact @boundg25) (by decide) (by decide)

def g707p2 : Rule (edge g707) :=
  labelled_rule g707 g709 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg709) (by exact @boundg1) (by decide) (by decide)

def g711 : Edges 8 := [(2,1), (3,1), (4,1), (5,0), (6,5), (7,5)]

theorem boundg711 : Universal (edge g711) 9 :=
  combine_pieces g711 g120 g252 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3]).get
    6 5 (by exact @boundg120) (by exact @boundg252) (by decide) (by decide)

def g707p1 : Rule (edge g707) :=
  labelled_rule g707 g1 g711 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg1) (by exact @boundg711) (by decide) (by decide)

theorem boundg707 : Universal (edge g707) 15 :=
  ScoreSeed.by_scores ([g707p2, g707p1] : List (Rule (edge g707))).get 15 7 8 (by decide) (PortOrder.turn_middle (D:=edge g707) (E:=edge g708) (by decide) middle111 (by decide))

theorem boundg706 : Universal (edge g706) 17 :=
  combine_pieces g706 g707 g343 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    15 8 (by exact @boundg707) (by exact @boundg343) (by decide) (by decide)

def g703p0 : Rule (edge g703) :=
  labelled_rule g703 g37 g706 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
    1 17 (by exact @boundg37) (by exact @boundg706) (by decide) (by decide)

def g712 : Edges 15 := [(0,1), (0,9), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (10,9), (10,11), (10,12), (10,13), (14,0)]

def g713 : Edges 11 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9), (10,0)]

noncomputable def middle112grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0]).get

theorem middle112 : PortOrder.Middle (edge g713) 18 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g713) middle112grade 18 7 9 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (10,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g713) (edge g37) middle112grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g714 : Edges 10 := [(0,1), (0,5), (2,1), (3,2), (4,2), (9,0)]

theorem boundg714 : Universal (edge g714) 10 :=
  combine_pieces g714 g376 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6]).get
    9 3 (by exact @boundg376) (by exact @boundg25) (by decide) (by decide)

def g713p6 : Rule (edge g713) :=
  labelled_rule g713 g1 g714 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg714) (by decide) (by decide)

def g715 : Edges 10 := [(0,4), (2,1), (3,1), (5,4), (5,6), (5,7), (5,8), (9,0)]

theorem boundg715 : Universal (edge g715) 11 :=
  combine_pieces g715 g623 g14 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 4 (by exact @boundg623) (by exact @boundg14) (by decide) (by decide)

def g713p1 : Rule (edge g713) :=
  labelled_rule g713 g715 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg715) (by exact @boundg1) (by decide) (by decide)

theorem boundg713 : Universal (edge g713) 18 :=
  ScoreSeed.by_scores ([g713p6, g713p1] : List (Rule (edge g713))).get 18 7 9 (by decide) middle112

theorem boundg712 : Universal (edge g712) 18 :=
  combine_pieces g712 g713 g120 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @boundg713) (by exact @boundg120) (by decide) (by decide)

def g703p2 : Rule (edge g703) :=
  labelled_rule g703 g1 g712 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg1) (by exact @boundg712) (by decide) (by decide)

theorem case314892748 : Universal (edge g703) 30 :=
  ScoreSeed.by_scores ([g703p1, g703p0, g703p2] : List (Rule (edge g703))).get 30 14 16 (by decide) middle110

noncomputable def roles314892748 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 5 8 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def record314892748 (body : ∀ p,Universal (edge ((PortOrder.forests g37 g343 g704 g1) p)) ((PortOrder.four 1 8 9 0) p)) : PortOrder.Rule (edge g703) :=
  PortOrder.labelled g703 (PortOrder.four 1 5 8 0) (PortOrder.four 1 8 9 0) (PortOrder.four 14 8 14 0) (PortOrder.forests g37 g343 g704 g1) body roles314892748 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g703.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g343 g704 g1) p)) (roles314892748 e.1) (roles314892748 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry314892748 : PortOrder.Entry where
  id := "c16-314892748"
  tree := g703
  left := 0
  right := 1
  size := (PortOrder.four 1 5 8 0)
  budget := (PortOrder.four 1 8 9 0)
  pieces := (PortOrder.forests g37 g343 g704 g1)
  marked := fun body => PortOrder.on_balanced_arc (record314892748 body) 0 1 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 14 8 14 0) p ≤ 14; decide)
  universal := by exact @case314892748

def g716 : Edges 16 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (6,2), (8,7), (8,9), (8,10), (11,7), (12,0), (12,13), (14,13), (15,13)]

def g717 : Edges 10 := [(2,1), (2,3), (2,4), (5,1), (6,0), (6,7), (8,7), (9,7)]

def g718 : Edges 5 := [(1,0), (1,2), (1,3), (4,0)]

def g719 : Edges 4 := [(3,0)]

theorem boundg719 : Universal (edge g719) 4 :=
  combine_pieces g719 g7 g9 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @boundg7) (by exact @boundg9) (by decide) (by decide)

def g718p1 : Rule (edge g718) :=
  labelled_rule g718 g1 g719 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg1) (by exact @boundg719) (by decide) (by decide)

theorem boundg718 : Universal (edge g718) 8 :=
  by_window ([g718p1] : List (Rule (edge g718))).get 8 0 4 (by decide) (by decide)

theorem boundg717 : Universal (edge g717) 13 :=
  combine_pieces g717 g549 g718 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 8 (by exact @boundg549) (by exact @boundg718) (by decide) (by decide)

noncomputable def a57roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 10 4 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 10)⟩, .inr ⟨(false,true),(5 : Fin 10)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(6 : Fin 10)⟩, .inr ⟨(false,true),(7 : Fin 10)⟩, .inr ⟨(false,true),(8 : Fin 10)⟩, .inr ⟨(false,true),(9 : Fin 10)⟩]).get

noncomputable def a57 : PortOrder.Rule (edge g716) :=
  PortOrder.labelled g716 (PortOrder.four 0 10 4 0) (PortOrder.four 0 13 4 0) (PortOrder.four 0 13 14 0)
    (PortOrder.forests g1 g717 g18 g1) (PortOrder.four_bounds g1 g717 g18 g1 (by exact @boundg1) (by exact @boundg717) (by exact @boundg18) (by exact @boundg1))
    a57roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g716.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g717 g18 g1) p)) (a57roles e.1) (a57roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked318015378 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 1=x ∧ f 7=y ∧ ∀ u v,edge g716 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a57 1 7 rfl rfl (by decide) R ht x y xy dx dy

theorem case318015378 : Universal (edge g716) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g716))).get ([a57] : List (PortOrder.Rule (edge g716))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles318015378 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 10 4 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 10)⟩, .inr ⟨(false,true),(5 : Fin 10)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(6 : Fin 10)⟩, .inr ⟨(false,true),(7 : Fin 10)⟩, .inr ⟨(false,true),(8 : Fin 10)⟩, .inr ⟨(false,true),(9 : Fin 10)⟩]).get

noncomputable def record318015378 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g717 g18 g1) p)) ((PortOrder.four 0 11 4 0) p)) : PortOrder.Rule (edge g716) :=
  PortOrder.labelled g716 (PortOrder.four 0 10 4 0) (PortOrder.four 0 11 4 0) (PortOrder.four 0 11 14 0) (PortOrder.forests g1 g717 g18 g1) body roles318015378 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g716.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g717 g18 g1) p)) (roles318015378 e.1) (roles318015378 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry318015378 : PortOrder.Entry where
  id := "c16-318015378"
  tree := g716
  left := 1
  right := 7
  size := (PortOrder.four 0 10 4 0)
  budget := (PortOrder.four 0 11 4 0)
  pieces := (PortOrder.forests g1 g717 g18 g1)
  marked := fun body => PortOrder.on_balanced_arc (record318015378 body) 1 7 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 11 14 0) p ≤ 14; decide)
  universal := by exact @case318015378

def g720 : Edges 16 := [(0,1), (0,9), (0,13), (2,1), (2,3), (4,3), (5,3), (6,1), (6,7), (6,8), (10,9), (10,11), (10,12), (14,13), (15,13)]

def g721 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (5,7), (9,8), (9,10), (9,11)]

theorem boundg721 : Universal (edge g721) 14 :=
  combine_pieces g721 g654 g29 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    14 6 (by exact @boundg654) (by exact @boundg29) (by decide) (by decide)

noncomputable def a58roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 2 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def a58 : PortOrder.Rule (edge g720) :=
  PortOrder.labelled g720 (PortOrder.four 0 12 2 0) (PortOrder.four 0 14 2 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g721 g9 g1) (PortOrder.four_bounds g1 g721 g9 g1 (by exact @boundg1) (by exact @boundg721) (by exact @boundg9) (by exact @boundg1))
    a58roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g720.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g721 g9 g1) p)) (a58roles e.1) (a58roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked320019001 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 13=y ∧ ∀ u v,edge g720 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a58 0 13 rfl rfl (by decide) R ht x y xy dx dy

def g722 : Edges 15 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (5,7), (9,8), (9,10), (9,11), (13,12), (14,12)]

def g723 : Edges 7 := [(1,0), (1,2), (1,3), (5,4), (6,4)]

theorem boundg723 : Universal (edge g723) 8 :=
  combine_pieces g723 g29 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2]).get
    6 4 (by exact @boundg29) (by exact @boundg14) (by decide) (by decide)

theorem boundg722 : Universal (edge g722) 16 :=
  combine_pieces g722 g654 g723 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 8 (by exact @boundg654) (by exact @boundg723) (by decide) (by decide)

def g720p0 : Rule (edge g720) :=
  labelled_rule g720 g1 g722 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg722) (by decide) (by decide)

def g724 : Edges 15 := [(0,8), (0,12), (1,2), (3,2), (4,2), (5,6), (5,7), (9,8), (9,10), (9,11), (13,12), (14,12)]

def g725 : Edges 8 := [(0,1), (0,5), (2,1), (2,3), (2,4), (6,5), (7,5)]

noncomputable def a59roles : Fin 8 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 2 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def a59 : PortOrder.Rule (edge g725) :=
  PortOrder.labelled g725 (PortOrder.four 0 4 2 0) (PortOrder.four 0 6 2 0) (PortOrder.four 0 6 6 0)
    (PortOrder.forests g1 g29 g9 g1) (PortOrder.four_bounds g1 g29 g9 g1 (by exact @boundg1) (by exact @boundg29) (by exact @boundg9) (by exact @boundg1))
    a59roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g725.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g29 g9 g1) p)) (a59roles e.1) (a59roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg725 : Universal (edge g725) 14 :=
  PortOrder.by_crossing ([] : List (Rule (edge g725))).get ([a59] : List (PortOrder.Rule (edge g725))).get 14 7 (by decide) (by decide) (by decide)

theorem boundg724 : Universal (edge g724) 16 :=
  combine_pieces g724 g725 g652 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @boundg725) (by exact @boundg652) (by decide) (by decide)

def g720p1 : Rule (edge g720) :=
  labelled_rule g720 g724 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg724) (by exact @boundg1) (by decide) (by decide)

theorem case320019001 : Universal (edge g720) 30 :=
  PortOrder.balanced ([g720p0, g720p1] : List (Rule (edge g720))).get a58 (by decide) (by decide)

noncomputable def roles320019001 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 2 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def record320019001 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g721 g9 g1) p)) ((PortOrder.four 0 13 2 0) p)) : PortOrder.Rule (edge g720) :=
  PortOrder.labelled g720 (PortOrder.four 0 12 2 0) (PortOrder.four 0 13 2 0) (PortOrder.four 0 13 14 0) (PortOrder.forests g1 g721 g9 g1) body roles320019001 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g720.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g721 g9 g1) p)) (roles320019001 e.1) (roles320019001 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry320019001 : PortOrder.Entry where
  id := "c16-320019001"
  tree := g720
  left := 0
  right := 13
  size := (PortOrder.four 0 12 2 0)
  budget := (PortOrder.four 0 13 2 0)
  pieces := (PortOrder.forests g1 g721 g9 g1)
  marked := fun body => PortOrder.on_balanced_arc (record320019001 body) 0 13 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 13 14 0) p ≤ 14; decide)
  universal := by exact @case320019001

def g726 : Edges 16 := [(0,1), (0,9), (0,13), (2,1), (3,2), (3,4), (3,5), (6,1), (6,7), (6,8), (9,10), (11,10), (12,10), (14,13), (15,13)]

def g727 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (5,7), (8,9), (10,9), (11,9)]

theorem boundg727 : Universal (edge g727) 14 :=
  combine_pieces g727 g661 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 6 (by exact @boundg661) (by exact @boundg22) (by decide) (by decide)

noncomputable def a60roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 2 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def a60 : PortOrder.Rule (edge g726) :=
  PortOrder.labelled g726 (PortOrder.four 0 12 2 0) (PortOrder.four 0 14 2 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g727 g9 g1) (PortOrder.four_bounds g1 g727 g9 g1 (by exact @boundg1) (by exact @boundg727) (by exact @boundg9) (by exact @boundg1))
    a60roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g726.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g727 g9 g1) p)) (a60roles e.1) (a60roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked320019028 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 13=y ∧ ∀ u v,edge g726 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a60 0 13 rfl rfl (by decide) R ht x y xy dx dy

def g728 : Edges 15 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (5,7), (8,9), (10,9), (11,9), (13,12), (14,12)]

def g729 : Edges 7 := [(0,1), (2,1), (3,1), (5,4), (6,4)]

theorem boundg729 : Universal (edge g729) 8 :=
  combine_pieces g729 g22 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2]).get
    6 4 (by exact @boundg22) (by exact @boundg14) (by decide) (by decide)

theorem boundg728 : Universal (edge g728) 16 :=
  combine_pieces g728 g661 g729 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 8 (by exact @boundg661) (by exact @boundg729) (by decide) (by decide)

def g726p0 : Rule (edge g726) :=
  labelled_rule g726 g1 g728 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg728) (by decide) (by decide)

def g730 : Edges 15 := [(0,8), (0,12), (2,1), (2,3), (2,4), (5,6), (5,7), (8,9), (10,9), (11,9), (13,12), (14,12)]

def g731 : Edges 8 := [(0,1), (0,5), (1,2), (3,2), (4,2), (6,5), (7,5)]

def g732 : Edges 7 := [(0,1), (1,2), (3,2), (4,2)]

def g733 : Edges 5 := [(0,1), (1,2), (3,2), (4,2)]

def g734 : Edges 4 := [(0,1), (1,2), (3,2)]

def g734p1 : Rule (edge g734) :=
  labelled_rule g734 g37 g7 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    1 2 (by exact @boundg37) (by exact @boundg7) (by decide) (by decide)

def g734p3 : Rule (edge g734) :=
  labelled_rule g734 g1 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ())]).get
    0 3 (by exact @boundg1) (by exact @boundg108) (by decide) (by decide)

theorem boundg734 : Universal (edge g734) 4 :=
  by_window ([g734p1, g734p3] : List (Rule (edge g734))).get 4 0 2 (by decide) (by decide)

def g733p3 : Rule (edge g733) :=
  labelled_rule g733 g1 g734 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3)]).get
    0 4 (by exact @boundg1) (by exact @boundg734) (by decide) (by decide)

noncomputable def a61roles : Fin 5 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 0 2 0) p)) :=
  ([.inr ⟨(false,false),(0 : Fin 1)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def a61 : PortOrder.Rule (edge g733) :=
  PortOrder.labelled g733 (PortOrder.four 1 0 2 0) (PortOrder.four 1 0 2 0) (PortOrder.four 3 0 2 0)
    (PortOrder.forests g37 g1 g9 g1) (PortOrder.four_bounds g37 g1 g9 g1 (by exact @boundg37) (by exact @boundg1) (by exact @boundg9) (by exact @boundg1))
    a61roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g733.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g1 g9 g1) p)) (a61roles e.1) (a61roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg733 : Universal (edge g733) 7 :=
  PortOrder.by_crossing ([g733p3] : List (Rule (edge g733))).get ([a61] : List (PortOrder.Rule (edge g733))).get 7 3 (by decide) (by decide) (by decide)

theorem boundg732 : Universal (edge g732) 7 :=
  combine_pieces g732 g733 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    7 2 (by exact @boundg733) (by exact @boundg9) (by decide) (by decide)

def g731p5 : Rule (edge g731) :=
  labelled_rule g731 g732 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6]).get
    7 0 (by exact @boundg732) (by exact @boundg1) (by decide) (by decide)

def g731p1 : Rule (edge g731) :=
  labelled_rule g731 g22 g14 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg22) (by exact @boundg14) (by decide) (by decide)

theorem boundg731 : Universal (edge g731) 12 :=
  by_window ([g731p5, g731p1] : List (Rule (edge g731))).get 12 6 0 (by decide) (by decide)

theorem boundg730 : Universal (edge g730) 16 :=
  combine_pieces g730 g731 g659 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg731) (by exact @boundg659) (by decide) (by decide)

def g726p1 : Rule (edge g726) :=
  labelled_rule g726 g730 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg730) (by exact @boundg1) (by decide) (by decide)

theorem case320019028 : Universal (edge g726) 30 :=
  PortOrder.balanced ([g726p0, g726p1] : List (Rule (edge g726))).get a60 (by decide) (by decide)

noncomputable def roles320019028 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 2 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def record320019028 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g727 g9 g1) p)) ((PortOrder.four 0 13 2 0) p)) : PortOrder.Rule (edge g726) :=
  PortOrder.labelled g726 (PortOrder.four 0 12 2 0) (PortOrder.four 0 13 2 0) (PortOrder.four 0 13 14 0) (PortOrder.forests g1 g727 g9 g1) body roles320019028 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g726.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g727 g9 g1) p)) (roles320019028 e.1) (roles320019028 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry320019028 : PortOrder.Entry where
  id := "c16-320019028"
  tree := g726
  left := 0
  right := 13
  size := (PortOrder.four 0 12 2 0)
  budget := (PortOrder.four 0 13 2 0)
  pieces := (PortOrder.forests g1 g727 g9 g1)
  marked := fun body => PortOrder.on_balanced_arc (record320019028 body) 0 13 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 13 14 0) p ≤ 14; decide)
  universal := by exact @case320019028

def g735 : Edges 16 := [(0,1), (0,9), (0,13), (2,1), (3,2), (3,4), (3,5), (6,1), (6,7), (6,8), (10,9), (10,11), (10,12), (14,13), (15,13)]

def g736 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (5,7), (9,8), (9,10), (9,11)]

theorem boundg736 : Universal (edge g736) 14 :=
  combine_pieces g736 g661 g29 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 6 (by exact @boundg661) (by exact @boundg29) (by decide) (by decide)

noncomputable def a62roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 2 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def a62 : PortOrder.Rule (edge g735) :=
  PortOrder.labelled g735 (PortOrder.four 0 12 2 0) (PortOrder.four 0 14 2 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g736 g9 g1) (PortOrder.four_bounds g1 g736 g9 g1 (by exact @boundg1) (by exact @boundg736) (by exact @boundg9) (by exact @boundg1))
    a62roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g735.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g736 g9 g1) p)) (a62roles e.1) (a62roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked320019029 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 13=y ∧ ∀ u v,edge g735 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a62 0 13 rfl rfl (by decide) R ht x y xy dx dy

def g737 : Edges 15 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (5,7), (9,8), (9,10), (9,11), (13,12), (14,12)]

theorem boundg737 : Universal (edge g737) 16 :=
  combine_pieces g737 g661 g723 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 8 (by exact @boundg661) (by exact @boundg723) (by decide) (by decide)

def g735p0 : Rule (edge g735) :=
  labelled_rule g735 g1 g737 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg737) (by decide) (by decide)

def g738 : Edges 15 := [(0,8), (0,12), (2,1), (2,3), (2,4), (5,6), (5,7), (9,8), (9,10), (9,11), (13,12), (14,12)]

theorem boundg738 : Universal (edge g738) 16 :=
  combine_pieces g738 g725 g659 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @boundg725) (by exact @boundg659) (by decide) (by decide)

def g735p1 : Rule (edge g735) :=
  labelled_rule g735 g738 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg738) (by exact @boundg1) (by decide) (by decide)

theorem case320019029 : Universal (edge g735) 30 :=
  PortOrder.balanced ([g735p0, g735p1] : List (Rule (edge g735))).get a62 (by decide) (by decide)

noncomputable def roles320019029 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 2 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def record320019029 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g736 g9 g1) p)) ((PortOrder.four 0 13 2 0) p)) : PortOrder.Rule (edge g735) :=
  PortOrder.labelled g735 (PortOrder.four 0 12 2 0) (PortOrder.four 0 13 2 0) (PortOrder.four 0 13 14 0) (PortOrder.forests g1 g736 g9 g1) body roles320019029 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g735.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g736 g9 g1) p)) (roles320019029 e.1) (roles320019029 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry320019029 : PortOrder.Entry where
  id := "c16-320019029"
  tree := g735
  left := 0
  right := 13
  size := (PortOrder.four 0 12 2 0)
  budget := (PortOrder.four 0 13 2 0)
  pieces := (PortOrder.forests g1 g736 g9 g1)
  marked := fun body => PortOrder.on_balanced_arc (record320019029 body) 0 13 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 13 14 0) p ≤ 14; decide)
  universal := by exact @case320019029

def g739 : Edges 16 := [(1,0), (1,2), (1,6), (2,3), (4,3), (5,3), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (12,15)]

def g740 : Edges 12 := [(0,1), (0,5), (1,2), (3,2), (4,2), (6,5), (7,5), (8,9), (8,10), (8,11)]

theorem boundg740 : Universal (edge g740) 14 :=
  combine_pieces g740 g731 g77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 6 (by exact @boundg731) (by exact @boundg77) (by decide) (by decide)

noncomputable def a63roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a63 : PortOrder.Rule (edge g739) :=
  PortOrder.labelled g739 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g7 g740 g1) (PortOrder.four_bounds g1 g7 g740 g1 (by exact @boundg1) (by exact @boundg7) (by exact @boundg740) (by exact @boundg1))
    a63roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g739.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g7 g740 g1) p)) (a63roles e.1) (a63roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked320113264 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 9=x ∧ f 0=y ∧ ∀ u v,edge g739 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a63 9 0 rfl rfl (by decide) R ht x y xy dx dy

def g741 : Edges 15 := [(0,1), (0,5), (1,2), (3,2), (4,2), (6,5), (7,5), (8,9), (10,9), (11,12), (11,13), (11,14)]

theorem boundg741 : Universal (edge g741) 16 :=
  combine_pieces g741 g731 g666 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 8 (by exact @boundg731) (by exact @boundg666) (by decide) (by decide)

def g739p0 : Rule (edge g739) :=
  labelled_rule g739 g741 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg741) (by exact @boundg1) (by decide) (by decide)

def g742 : Edges 15 := [(1,2), (3,2), (4,2), (6,5), (7,5), (8,0), (8,9), (10,9), (11,0), (11,12), (11,13), (11,14)]

theorem boundg742 : Universal (edge g742) 16 :=
  combine_pieces g742 g668 g729 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @boundg668) (by exact @boundg729) (by decide) (by decide)

def g739p1 : Rule (edge g739) :=
  labelled_rule g739 g1 g742 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg742) (by decide) (by decide)

theorem case320113264 : Universal (edge g739) 30 :=
  PortOrder.balanced ([g739p0, g739p1] : List (Rule (edge g739))).get a63 (by decide) (by decide)

noncomputable def roles320113264 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def record320113264 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g7 g740 g1) p)) ((PortOrder.four 0 2 13 0) p)) : PortOrder.Rule (edge g739) :=
  PortOrder.labelled g739 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0) (PortOrder.forests g1 g7 g740 g1) body roles320113264 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g739.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g7 g740 g1) p)) (roles320113264 e.1) (roles320113264 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry320113264 : PortOrder.Entry where
  id := "c16-320113264"
  tree := g739
  left := 9
  right := 0
  size := (PortOrder.four 0 2 12 0)
  budget := (PortOrder.four 0 2 13 0)
  pieces := (PortOrder.forests g1 g7 g740 g1)
  marked := fun body => PortOrder.on_balanced_arc (record320113264 body) 9 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 13 0) p ≤ 14; decide)
  universal := by exact @case320113264

def g743 : Edges 16 := [(1,0), (1,2), (1,6), (2,3), (4,3), (5,3), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (12,15)]

noncomputable def a64roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a64 : PortOrder.Rule (edge g743) :=
  PortOrder.labelled g743 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g44 g1 g740 g1) (PortOrder.four_bounds g44 g1 g740 g1 (by exact @boundg44) (by exact @boundg1) (by exact @boundg740) (by exact @boundg1))
    a64roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g743.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g44 g1 g740 g1) p)) (a64roles e.1) (a64roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked320113268 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 9=x ∧ f 0=y ∧ ∀ u v,edge g743 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a64 9 0 rfl rfl (by decide) R ht x y xy dx dy

def g744 : Edges 15 := [(0,1), (0,5), (1,2), (3,2), (4,2), (6,5), (7,5), (9,8), (9,10), (11,12), (11,13), (11,14)]

theorem boundg744 : Universal (edge g744) 16 :=
  combine_pieces g744 g731 g672 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 8 (by exact @boundg731) (by exact @boundg672) (by decide) (by decide)

def g743p0 : Rule (edge g743) :=
  labelled_rule g743 g744 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg744) (by exact @boundg1) (by decide) (by decide)

def g745 : Edges 15 := [(1,2), (3,2), (4,2), (6,5), (7,5), (8,0), (9,8), (9,10), (11,0), (11,12), (11,13), (11,14)]

theorem boundg745 : Universal (edge g745) 16 :=
  combine_pieces g745 g674 g729 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @boundg674) (by exact @boundg729) (by decide) (by decide)

def g743p1 : Rule (edge g743) :=
  labelled_rule g743 g1 g745 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg745) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch
