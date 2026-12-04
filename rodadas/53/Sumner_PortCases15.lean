import Sumner_PortCases14

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def record326495960 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g785 g44 g1) p)) ((PortOrder.four 0 13 2 0) p)) : PortOrder.Rule (edge g791) :=
  PortOrder.labelled g791 (PortOrder.four 0 12 2 0) (PortOrder.four 0 13 2 0) (PortOrder.four 0 13 14 0) (PortOrder.forests g1 g785 g44 g1) body roles326495960 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g791.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g785 g44 g1) p)) (roles326495960 e.1) (roles326495960 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry326495960 : PortOrder.Entry where
  id := "c16-326495960"
  tree := g791
  left := 0
  right := 9
  size := (PortOrder.four 0 12 2 0)
  budget := (PortOrder.four 0 13 2 0)
  pieces := (PortOrder.forests g1 g785 g44 g1)
  marked := fun body => PortOrder.on_balanced_arc (record326495960 body) 0 9 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 13 14 0) p ≤ 14; decide)
  universal := by exact @case326495960

def g794 : Edges 16 := [(0,1), (0,9), (0,13), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (10,9), (11,9), (12,9), (14,13), (15,13)]

def g795 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (9,8), (10,8)]

def g796 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7)]

def g797 : Edges 7 := [(4,0), (4,5), (4,6)]

theorem boundg797 : Universal (edge g797) 7 :=
  combine_pieces g797 g29 g25 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3]).get
    6 3 (by exact @boundg29) (by exact @boundg25) (by decide) (by decide)

def g796p1 : Rule (edge g796) :=
  labelled_rule g796 g1 g797 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg797) (by decide) (by decide)

theorem boundg796 : Universal (edge g796) 14 :=
  by_window ([g796p1] : List (Rule (edge g796))).get 14 0 7 (by decide) (by decide)

theorem boundg795 : Universal (edge g795) 14 :=
  combine_pieces g795 g796 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    14 4 (by exact @boundg796) (by exact @boundg14) (by decide) (by decide)

noncomputable def a71roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩]).get

noncomputable def a71 : PortOrder.Rule (edge g794) :=
  PortOrder.labelled g794 (PortOrder.four 0 11 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g795 g25 g1) (PortOrder.four_bounds g1 g795 g25 g1 (by exact @boundg1) (by exact @boundg795) (by exact @boundg25) (by exact @boundg1))
    a71roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g794.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g795 g25 g1) p)) (a71roles e.1) (a71roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked327143148 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 9=y ∧ ∀ u v,edge g794 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a71 0 9 rfl rfl (by decide) R ht x y xy dx dy

def g798 : Edges 15 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (9,8), (10,8), (11,8), (13,12), (14,12)]

theorem boundg798 : Universal (edge g798) 16 :=
  combine_pieces g798 g796 g655 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 8 (by exact @boundg796) (by exact @boundg655) (by decide) (by decide)

def g794p0 : Rule (edge g794) :=
  labelled_rule g794 g1 g798 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg798) (by decide) (by decide)

def g799 : Edges 15 := [(0,8), (0,12), (1,2), (1,3), (1,4), (5,6), (5,7), (9,8), (10,8), (11,8), (13,12), (14,12)]

def g800 : Edges 7 := [(0,1), (0,2), (0,3), (4,5), (4,6)]

theorem boundg800 : Universal (edge g800) 8 :=
  combine_pieces g800 g77 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2]).get
    6 4 (by exact @boundg77) (by exact @boundg5) (by decide) (by decide)

theorem boundg799 : Universal (edge g799) 16 :=
  combine_pieces g799 g649 g800 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @boundg649) (by exact @boundg800) (by decide) (by decide)

def g794p1 : Rule (edge g794) :=
  labelled_rule g794 g799 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg799) (by exact @boundg1) (by decide) (by decide)

theorem case327143148 : Universal (edge g794) 30 :=
  PortOrder.balanced ([g794p0, g794p1] : List (Rule (edge g794))).get a71 (by decide) (by decide)

noncomputable def roles327143148 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩]).get

noncomputable def record327143148 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g795 g25 g1) p)) ((PortOrder.four 0 12 3 0) p)) : PortOrder.Rule (edge g794) :=
  PortOrder.labelled g794 (PortOrder.four 0 11 3 0) (PortOrder.four 0 12 3 0) (PortOrder.four 0 12 14 0) (PortOrder.forests g1 g795 g25 g1) body roles327143148 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g794.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g795 g25 g1) p)) (roles327143148 e.1) (roles327143148 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry327143148 : PortOrder.Entry where
  id := "c16-327143148"
  tree := g794
  left := 0
  right := 9
  size := (PortOrder.four 0 11 3 0)
  budget := (PortOrder.four 0 12 3 0)
  pieces := (PortOrder.forests g1 g795 g25 g1)
  marked := fun body => PortOrder.on_balanced_arc (record327143148 body) 0 9 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 12 14 0) p ≤ 14; decide)
  universal := by exact @case327143148

def g801 : Edges 16 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (2,6), (7,1), (8,1), (10,9), (11,9), (12,9), (13,9), (14,0), (15,0)]

def g802 : Edges 7 := [(0,1), (0,2), (0,3), (0,4)]

theorem boundg802 : Universal (edge g802) 8 :=
  combine_pieces g802 g84 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    8 2 (by exact @boundg84) (by exact @boundg9) (by decide) (by decide)

noncomputable def a72roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 5 7 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a72 : PortOrder.Rule (edge g801) :=
  PortOrder.labelled g801 (PortOrder.four 2 5 7 0) (PortOrder.four 2 8 8 0) (PortOrder.four 14 8 13 0)
    (PortOrder.forests g9 g291 g802 g1) (PortOrder.four_bounds g9 g291 g802 g1 (by exact @boundg9) (by exact @boundg291) (by exact @boundg802) (by exact @boundg1))
    a72roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g801.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g291 g802 g1) p)) (a72roles e.1) (a72roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked329254634 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 1=y ∧ ∀ u v,edge g801 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a72 0 1 rfl rfl (by decide) R ht x y xy dx dy

def g803 : Edges 15 := [(0,8), (1,2), (1,3), (1,4), (1,5), (9,8), (10,8), (11,8), (12,8), (13,0), (14,0)]

def g804 : Edges 8 := [(0,1), (2,1), (3,1), (4,1), (5,1), (6,0), (7,0)]

def g805 : Edges 8 := [(0,6), (0,7), (1,0), (1,2), (1,3), (1,4), (1,5)]

noncomputable def middle113grade : Fin 8 → ℕ := ([6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle113 : PortOrder.Middle (edge g805) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g805) middle113grade 13 5 6 {0}
    [(1,0,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,1,true,0), (6,0,true,0), (7,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g805) (edge g37) middle113grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g806 : Edges 7 := [(5,0), (6,0)]

theorem boundg806 : Universal (edge g806) 7 :=
  combine_pieces g806 g14 g2 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2]).get
    4 4 (by exact @boundg14) (by exact @boundg2) (by decide) (by decide)

def g804p1 : Rule (edge g804) :=
  labelled_rule g804 g806 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg806) (by exact @boundg1) (by decide) (by decide)

def g804p0 : Rule (edge g804) :=
  labelled_rule g804 g9 g291 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 8 (by exact @boundg9) (by exact @boundg291) (by decide) (by decide)

def g807 : Edges 7 := [(0,1), (2,1), (3,1), (4,1), (5,0), (6,0)]

def g808 : Edges 7 := [(0,5), (0,6), (1,0), (1,2), (1,3), (1,4)]

noncomputable def middle114grade : Fin 7 → ℕ := ([5, 0, 0, 0, 0, 0, 0]).get

theorem middle114 : PortOrder.Middle (edge g808) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g808) middle114grade 10 4 5 {0}
    [(1,0,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,0,true,0), (6,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g808) (edge g37) middle114grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g809 : Edges 6 := [(4,0), (5,0)]

theorem boundg809 : Universal (edge g809) 6 :=
  combine_pieces g809 g14 g25 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2]).get
    4 3 (by exact @boundg14) (by exact @boundg25) (by decide) (by decide)

def g807p1 : Rule (edge g807) :=
  labelled_rule g807 g809 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg809) (by exact @boundg1) (by decide) (by decide)

def g807p0 : Rule (edge g807) :=
  labelled_rule g807 g9 g120 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 6 (by exact @boundg9) (by exact @boundg120) (by decide) (by decide)

def g810 : Edges 6 := [(0,1), (2,1), (3,1), (4,0), (5,0)]

def g810p2 : Rule (edge g810) :=
  labelled_rule g810 g1 g358 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg358) (by decide) (by decide)

def g810p0 : Rule (edge g810) :=
  labelled_rule g810 g9 g14 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg14) (by decide) (by decide)

theorem boundg810 : Universal (edge g810) 8 :=
  by_window ([g810p2, g810p0] : List (Rule (edge g810))).get 8 0 4 (by decide) (by decide)

def g807p2 : Rule (edge g807) :=
  labelled_rule g807 g1 g810 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg1) (by exact @boundg810) (by decide) (by decide)

theorem boundg807 : Universal (edge g807) 10 :=
  ScoreSeed.by_scores ([g807p1, g807p0, g807p2] : List (Rule (edge g807))).get 10 4 5 (by decide) (PortOrder.turn_middle (D:=edge g807) (E:=edge g808) (by decide) middle114 (by decide))

def g804p2 : Rule (edge g804) :=
  labelled_rule g804 g1 g807 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg1) (by exact @boundg807) (by decide) (by decide)

theorem boundg804 : Universal (edge g804) 13 :=
  ScoreSeed.by_scores ([g804p1, g804p0, g804p2] : List (Rule (edge g804))).get 13 6 7 (by decide) (PortOrder.turn_middle (D:=edge g804) (E:=edge g805) (by decide) middle113 (by decide))

theorem boundg803 : Universal (edge g803) 16 :=
  combine_pieces g803 g804 g802 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @boundg804) (by exact @boundg802) (by decide) (by decide)

def g801p1 : Rule (edge g801) :=
  labelled_rule g801 g803 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg803) (by exact @boundg1) (by decide) (by decide)

def g811 : Edges 15 := [(0,1), (0,8), (6,1), (7,1), (9,8), (10,8), (11,8), (12,8), (13,0), (14,0)]

def g812 : Edges 11 := [(0,1), (0,4), (2,1), (3,1), (5,4), (6,4), (7,4), (8,4), (9,0), (10,0)]

noncomputable def middle115grade : Fin 11 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle115 : PortOrder.Middle (edge g812) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g812) middle115grade 17 7 8 {4}
    [(0,4,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (8,4,false,0), (1,0,true,0), (2,1,false,0), (3,1,false,0), (9,0,false,0), (10,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g812) (edge g37) middle115grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g813 : Edges 10 := [(0,1), (2,1), (3,1), (8,0), (9,0)]

theorem boundg813 : Universal (edge g813) 10 :=
  combine_pieces g813 g810 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg810) (by exact @boundg2) (by decide) (by decide)

def g812p4 : Rule (edge g812) :=
  labelled_rule g812 g813 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg813) (by exact @boundg1) (by decide) (by decide)

def g814 : Edges 8 := [(1,0), (2,0), (4,3), (5,3), (6,3), (7,3)]

theorem boundg814 : Universal (edge g814) 9 :=
  combine_pieces g814 g291 g14 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 4 (by exact @boundg291) (by exact @boundg14) (by decide) (by decide)

def g812p0 : Rule (edge g812) :=
  labelled_rule g812 g9 g814 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 9 (by exact @boundg9) (by exact @boundg814) (by decide) (by decide)

def g815 : Edges 10 := [(0,1), (0,3), (2,1), (4,3), (5,3), (6,3), (7,3), (8,0), (9,0)]

noncomputable def middle116grade : Fin 10 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle116 : PortOrder.Middle (edge g815) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g815) middle116grade 15 6 7 {3}
    [(0,3,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (7,3,false,0), (1,0,true,0), (2,1,false,0), (8,0,false,0), (9,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g815) (edge g37) middle116grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g816 : Edges 9 := [(0,1), (2,1), (7,0), (8,0)]

theorem boundg816 : Universal (edge g816) 9 :=
  combine_pieces g816 g358 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4]).get
    5 4 (by exact @boundg358) (by exact @boundg2) (by decide) (by decide)

def g815p3 : Rule (edge g815) :=
  labelled_rule g815 g816 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg816) (by exact @boundg1) (by decide) (by decide)

def g817 : Edges 7 := [(1,0), (3,2), (4,2), (5,2), (6,2)]

theorem boundg817 : Universal (edge g817) 8 :=
  combine_pieces g817 g291 g7 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 2 (by exact @boundg291) (by exact @boundg7) (by decide) (by decide)

def g815p0 : Rule (edge g815) :=
  labelled_rule g815 g9 g817 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 8 (by exact @boundg9) (by exact @boundg817) (by decide) (by decide)

def g818 : Edges 9 := [(0,1), (0,3), (2,1), (4,3), (5,3), (6,3), (7,0), (8,0)]

def g819 : Edges 6 := [(1,0), (3,2), (4,2), (5,2)]

theorem boundg819 : Universal (edge g819) 6 :=
  combine_pieces g819 g120 g7 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 2 (by exact @boundg120) (by exact @boundg7) (by decide) (by decide)

def g818p0 : Rule (edge g818) :=
  labelled_rule g818 g9 g819 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg9) (by exact @boundg819) (by decide) (by decide)

def g820 : Edges 8 := [(0,1), (0,2), (3,2), (4,2), (5,2), (6,0), (7,0)]

noncomputable def middle117grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle117 : PortOrder.Middle (edge g820) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g820) middle117grade 11 4 5 {0}
    [(1,0,true,0), (2,0,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,0,false,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g820) (edge g37) middle117grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g820p2 : Rule (edge g820) :=
  labelled_rule g820 g319 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg319) (by exact @boundg1) (by decide) (by decide)

def g821 : Edges 5 := [(2,1), (3,1), (4,1)]

theorem boundg821 : Universal (edge g821) 6 :=
  combine_pieces g821 g120 g37 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 1 (by exact @boundg120) (by exact @boundg37) (by decide) (by decide)

def g820p0 : Rule (edge g820) :=
  labelled_rule g820 g9 g821 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 6 (by exact @boundg9) (by exact @boundg821) (by decide) (by decide)

def g822 : Edges 7 := [(0,1), (0,2), (3,2), (4,2), (5,0), (6,0)]

def g822p0 : Rule (edge g822) :=
  labelled_rule g822 g9 g550 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg550) (by decide) (by decide)

def g823 : Edges 6 := [(0,1), (0,2), (3,2), (4,0), (5,0)]

def g824 : Edges 3 := [(2,1)]

theorem boundg824 : Universal (edge g824) 3 :=
  combine_pieces g824 g37 g7 ([.inl 0, .inr 0, .inr 1]).get
    1 2 (by exact @boundg37) (by exact @boundg7) (by decide) (by decide)

def g823p0 : Rule (edge g823) :=
  labelled_rule g823 g9 g824 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg9) (by exact @boundg824) (by decide) (by decide)

def g825 : Edges 5 := [(0,1), (0,2), (3,2), (4,0)]

theorem boundg825 : Universal (edge g825) 5 :=
  PortSmall.certified g825 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 3, 0]).get, ([3, 4, 1, 0, 2]).get, ([1, 2, 3, 0, 4]).get, ([0, 2, 1, 4, 3]).get, ([3, 4, 0, 2, 1]).get] (by decide) (by decide) (by decide)

def g823p4 : Rule (edge g823) :=
  labelled_rule g823 g1 g825 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg825) (by decide) (by decide)

theorem boundg823 : Universal (edge g823) 7 :=
  by_window ([g823p0, g823p4] : List (Rule (edge g823))).get 7 0 3 (by decide) (by decide)

def g822p3 : Rule (edge g822) :=
  labelled_rule g822 g1 g823 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg1) (by exact @boundg823) (by decide) (by decide)

theorem boundg822 : Universal (edge g822) 9 :=
  by_window ([g822p0, g822p3] : List (Rule (edge g822))).get 9 0 4 (by decide) (by decide)

def g820p3 : Rule (edge g820) :=
  labelled_rule g820 g1 g822 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg1) (by exact @boundg822) (by decide) (by decide)

theorem boundg820 : Universal (edge g820) 11 :=
  ScoreSeed.by_scores ([g820p2, g820p0, g820p3] : List (Rule (edge g820))).get 11 4 5 (by decide) middle117

def g818p2 : Rule (edge g818) :=
  labelled_rule g818 g1 g820 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg1) (by exact @boundg820) (by decide) (by decide)

theorem boundg818 : Universal (edge g818) 13 :=
  by_window ([g818p0, g818p2] : List (Rule (edge g818))).get 13 0 6 (by decide) (by decide)

def g815p4 : Rule (edge g815) :=
  labelled_rule g815 g1 g818 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg1) (by exact @boundg818) (by decide) (by decide)

theorem boundg815 : Universal (edge g815) 15 :=
  ScoreSeed.by_scores ([g815p3, g815p0, g815p4] : List (Rule (edge g815))).get 15 6 7 (by decide) middle116

def g812p2 : Rule (edge g812) :=
  labelled_rule g812 g1 g815 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @boundg1) (by exact @boundg815) (by decide) (by decide)

theorem boundg812 : Universal (edge g812) 17 :=
  ScoreSeed.by_scores ([g812p4, g812p0, g812p2] : List (Rule (edge g812))).get 17 7 8 (by decide) middle115

theorem boundg811 : Universal (edge g811) 17 :=
  combine_pieces g811 g812 g2 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 4 (by exact @boundg812) (by exact @boundg2) (by decide) (by decide)

def g801p2 : Rule (edge g801) :=
  labelled_rule g801 g1 g811 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg1) (by exact @boundg811) (by decide) (by decide)

def g826 : Edges 13 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,0), (7,0), (9,8), (10,8), (11,8), (12,8)]

def g827 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,0), (7,0)]

def g827p1 : Rule (edge g827) :=
  labelled_rule g827 g1 g806 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg806) (by decide) (by decide)

theorem boundg827 : Universal (edge g827) 14 :=
  by_window ([g827p1] : List (Rule (edge g827))).get 14 0 7 (by decide) (by decide)

theorem boundg826 : Universal (edge g826) 16 :=
  combine_pieces g826 g827 g291 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    14 8 (by exact @boundg827) (by exact @boundg291) (by decide) (by decide)

def g801p0 : Rule (edge g801) :=
  labelled_rule g801 g9 g826 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1]).get
    2 16 (by exact @boundg9) (by exact @boundg826) (by decide) (by decide)

theorem case329254634 : Universal (edge g801) 30 :=
  PortOrder.balanced ([g801p1, g801p2, g801p0] : List (Rule (edge g801))).get a72 (by decide) (by decide)

noncomputable def roles329254634 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 5 7 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def record329254634 (body : ∀ p,Universal (edge ((PortOrder.forests g9 g291 g802 g1) p)) ((PortOrder.four 2 8 8 0) p)) : PortOrder.Rule (edge g801) :=
  PortOrder.labelled g801 (PortOrder.four 2 5 7 0) (PortOrder.four 2 8 8 0) (PortOrder.four 14 8 13 0) (PortOrder.forests g9 g291 g802 g1) body roles329254634 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g801.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g291 g802 g1) p)) (roles329254634 e.1) (roles329254634 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry329254634 : PortOrder.Entry where
  id := "c16-329254634"
  tree := g801
  left := 0
  right := 1
  size := (PortOrder.four 2 5 7 0)
  budget := (PortOrder.four 2 8 8 0)
  pieces := (PortOrder.forests g9 g291 g802 g1)
  marked := fun body => PortOrder.on_balanced_arc (record329254634 body) 0 1 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 14 8 13 0) p ≤ 14; decide)
  universal := by exact @case329254634

def g828 : Edges 16 := [(0,1), (0,9), (0,14), (0,15), (2,1), (2,3), (2,4), (2,5), (2,6), (7,1), (8,1), (10,9), (11,9), (12,9), (13,9)]

def g829 : Edges 10 := [(0,3), (0,8), (0,9), (4,3), (5,3), (6,3), (7,3)]

def g830 : Edges 8 := [(0,1), (0,6), (0,7), (2,1), (3,1), (4,1), (5,1)]

def g831 : Edges 7 := [(0,5), (0,6)]

theorem boundg831 : Universal (edge g831) 7 :=
  combine_pieces g831 g5 g2 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2]).get
    4 4 (by exact @boundg5) (by exact @boundg2) (by decide) (by decide)

def g830p1 : Rule (edge g830) :=
  labelled_rule g830 g831 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg831) (by exact @boundg1) (by decide) (by decide)

theorem boundg830 : Universal (edge g830) 14 :=
  by_window ([g830p1] : List (Rule (edge g830))).get 14 7 0 (by decide) (by decide)

theorem boundg829 : Universal (edge g829) 14 :=
  combine_pieces g829 g830 g9 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 2 (by exact @boundg830) (by exact @boundg9) (by decide) (by decide)

noncomputable def a73roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 10)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a73 : PortOrder.Rule (edge g828) :=
  PortOrder.labelled g828 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g2 g829 g1) (PortOrder.four_bounds g1 g2 g829 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg829) (by exact @boundg1))
    a73roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g828.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g829 g1) p)) (a73roles e.1) (a73roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked329254946 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 2=x ∧ f 1=y ∧ ∀ u v,edge g828 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a73 2 1 rfl rfl (by decide) R ht x y xy dx dy

def g832 : Edges 15 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,0), (7,0), (9,8), (10,8), (11,8), (12,8)]

def g833 : Edges 7 := [(1,0), (2,0), (3,0), (4,0)]

theorem boundg833 : Universal (edge g833) 8 :=
  combine_pieces g833 g291 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    8 2 (by exact @boundg291) (by exact @boundg9) (by decide) (by decide)

theorem boundg832 : Universal (edge g832) 16 :=
  combine_pieces g832 g827 g833 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 8 (by exact @boundg827) (by exact @boundg833) (by decide) (by decide)

def g828p0 : Rule (edge g828) :=
  labelled_rule g828 g1 g832 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg832) (by decide) (by decide)

def g834 : Edges 15 := [(0,8), (0,13), (0,14), (1,2), (1,3), (1,4), (1,5), (9,8), (10,8), (11,8), (12,8)]

theorem boundg834 : Universal (edge g834) 16 :=
  combine_pieces g834 g830 g802 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @boundg830) (by exact @boundg802) (by decide) (by decide)

def g828p1 : Rule (edge g828) :=
  labelled_rule g828 g834 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg834) (by exact @boundg1) (by decide) (by decide)

theorem case329254946 : Universal (edge g828) 30 :=
  PortOrder.balanced ([g828p0, g828p1] : List (Rule (edge g828))).get a73 (by decide) (by decide)

noncomputable def roles329254946 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 10)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def record329254946 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g2 g829 g1) p)) ((PortOrder.four 0 4 11 0) p)) : PortOrder.Rule (edge g828) :=
  PortOrder.labelled g828 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0) (PortOrder.forests g1 g2 g829 g1) body roles329254946 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g828.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g829 g1) p)) (roles329254946 e.1) (roles329254946 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry329254946 : PortOrder.Entry where
  id := "c16-329254946"
  tree := g828
  left := 2
  right := 1
  size := (PortOrder.four 0 4 10 0)
  budget := (PortOrder.four 0 4 11 0)
  pieces := (PortOrder.forests g1 g2 g829 g1)
  marked := fun body => PortOrder.on_balanced_arc (record329254946 body) 2 1 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 11 0) p ≤ 14; decide)
  universal := by exact @case329254946

def g835 : Edges 16 := [(0,14), (0,15), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (7,1), (8,1), (9,0), (10,9), (11,9), (12,9), (13,9)]

noncomputable def a74roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 5 5 2) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩]).get

noncomputable def a74 : PortOrder.Rule (edge g835) :=
  PortOrder.labelled g835 (PortOrder.four 2 5 5 2) (PortOrder.four 2 8 8 2) (PortOrder.four 12 8 13 14)
    (PortOrder.forests g9 g84 g291 g9) (PortOrder.four_bounds g9 g84 g291 g9 (by exact @boundg9) (by exact @boundg84) (by exact @boundg291) (by exact @boundg9))
    a74roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g835.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g84 g291 g9) p)) (a74roles e.1) (a74roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked329254970 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 1=x ∧ f 0=y ∧ ∀ u v,edge g835 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a74 1 0 rfl rfl (by decide) R ht x y xy dx dy

def g836 : Edges 13 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,0), (7,0), (9,8), (10,8), (11,8), (12,8)]

def g837 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,0), (7,0)]

def g837p1 : Rule (edge g837) :=
  labelled_rule g837 g14 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2]).get
    4 4 (by exact @boundg14) (by exact @boundg2) (by decide) (by decide)

def g837p0 : Rule (edge g837) :=
  labelled_rule g837 g9 g84 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 8 (by exact @boundg9) (by exact @boundg84) (by decide) (by decide)

theorem boundg837 : Universal (edge g837) 12 :=
  by_window ([g837p1, g837p0] : List (Rule (edge g837))).get 12 2 4 (by decide) (by decide)

theorem boundg836 : Universal (edge g836) 16 :=
  combine_pieces g836 g837 g291 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    12 8 (by exact @boundg837) (by exact @boundg291) (by decide) (by decide)

def g835p0 : Rule (edge g835) :=
  labelled_rule g835 g836 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 0), .inr (.inl 1)]).get
    16 2 (by exact @boundg836) (by exact @boundg9) (by decide) (by decide)

def g838 : Edges 13 := [(0,11), (0,12), (1,2), (1,3), (1,4), (1,5), (6,0), (7,6), (8,6), (9,6), (10,6)]

def g839 : Edges 8 := [(0,6), (0,7), (1,0), (2,1), (3,1), (4,1), (5,1)]

def g839p1 : Rule (edge g839) :=
  labelled_rule g839 g2 g5 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2)]).get
    4 4 (by exact @boundg2) (by exact @boundg5) (by decide) (by decide)

def g839p0 : Rule (edge g839) :=
  labelled_rule g839 g291 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1)]).get
    8 2 (by exact @boundg291) (by exact @boundg9) (by decide) (by decide)

theorem boundg839 : Universal (edge g839) 12 :=
  by_window ([g839p1, g839p0] : List (Rule (edge g839))).get 12 4 2 (by decide) (by decide)

theorem boundg838 : Universal (edge g838) 16 :=
  combine_pieces g838 g839 g84 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg839) (by exact @boundg84) (by decide) (by decide)

def g835p1 : Rule (edge g835) :=
  labelled_rule g835 g9 g838 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    2 16 (by exact @boundg9) (by exact @boundg838) (by decide) (by decide)

def g840 : Edges 15 := [(0,13), (0,14), (1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,1), (8,0), (9,8), (10,8), (11,8), (12,8)]

noncomputable def middle118grade : Fin 15 → ℕ := ([12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle118 : PortOrder.Middle (edge g840) 24 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g840) middle118grade 24 9 13 {0}
    [(1,0,false,0), (8,0,false,0), (2,1,true,0), (6,1,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (12,8,false,0), (7,1,false,0), (13,0,true,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g840) (edge g37) middle118grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g841 : Edges 12 := [(0,10), (0,11), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,5)]

theorem boundg841 : Universal (edge g841) 14 :=
  combine_pieces g841 g839 g77 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 6 (by exact @boundg839) (by exact @boundg77) (by decide) (by decide)

def g840p1 : Rule (edge g840) :=
  labelled_rule g840 g9 g841 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 14 (by exact @boundg9) (by exact @boundg841) (by decide) (by decide)

def g842 : Edges 12 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,0), (8,7), (9,7), (10,7), (11,7)]

def g843 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,0)]

def g843p1 : Rule (edge g843) :=
  labelled_rule g843 g14 g25 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2]).get
    4 3 (by exact @boundg14) (by exact @boundg25) (by decide) (by decide)

def g843p0 : Rule (edge g843) :=
  labelled_rule g843 g9 g77 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 6 (by exact @boundg9) (by exact @boundg77) (by decide) (by decide)

theorem boundg843 : Universal (edge g843) 10 :=
  by_window ([g843p1, g843p0] : List (Rule (edge g843))).get 10 2 3 (by decide) (by decide)

theorem boundg842 : Universal (edge g842) 15 :=
  combine_pieces g842 g843 g291 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    10 8 (by exact @boundg843) (by exact @boundg291) (by decide) (by decide)

def g840p0 : Rule (edge g840) :=
  labelled_rule g840 g842 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inr (.inl 1)]).get
    15 2 (by exact @boundg842) (by exact @boundg9) (by decide) (by decide)

def g844 : Edges 14 := [(0,12), (0,13), (1,0), (1,2), (2,3), (2,4), (5,1), (6,1), (7,0), (8,7), (9,7), (10,7), (11,7)]

noncomputable def middle119grade : Fin 14 → ℕ := ([11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle119 : PortOrder.Middle (edge g844) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g844) middle119grade 22 9 11 {0}
    [(12,0,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (5,1,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (3,2,true,0), (4,2,true,0), (11,7,false,0), (6,1,false,0), (13,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g844) (edge g37) middle119grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g845 : Edges 11 := [(0,9), (0,10), (1,2), (1,3), (4,0), (5,4), (6,4), (7,4), (8,4)]

theorem boundg845 : Universal (edge g845) 12 :=
  combine_pieces g845 g839 g5 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @boundg839) (by exact @boundg5) (by decide) (by decide)

def g844p1 : Rule (edge g844) :=
  labelled_rule g844 g9 g845 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 12 (by exact @boundg9) (by exact @boundg845) (by decide) (by decide)

def g846 : Edges 11 := [(0,1), (1,2), (1,3), (4,0), (5,0), (7,6), (8,6), (9,6), (10,6)]

def g847 : Edges 6 := [(0,1), (1,2), (1,3), (4,0), (5,0)]

def g847p0 : Rule (edge g847) :=
  labelled_rule g847 g9 g5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg5) (by decide) (by decide)

def g848 : Edges 5 := [(0,1), (1,2), (1,3), (4,0)]

def g848p1 : Rule (edge g848) :=
  labelled_rule g848 g7 g9 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1]).get
    2 2 (by exact @boundg7) (by exact @boundg9) (by decide) (by decide)

def g848p0 : Rule (edge g848) :=
  labelled_rule g848 g37 g5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0]).get
    1 4 (by exact @boundg37) (by exact @boundg5) (by decide) (by decide)

theorem boundg848 : Universal (edge g848) 6 :=
  by_window ([g848p1, g848p0] : List (Rule (edge g848))).get 6 1 2 (by decide) (by decide)

def g847p4 : Rule (edge g847) :=
  labelled_rule g847 g1 g848 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 6 (by exact @boundg1) (by exact @boundg848) (by decide) (by decide)

theorem boundg847 : Universal (edge g847) 8 :=
  by_window ([g847p0, g847p4] : List (Rule (edge g847))).get 8 0 4 (by decide) (by decide)

theorem boundg846 : Universal (edge g846) 13 :=
  combine_pieces g846 g291 g847 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 8 (by exact @boundg291) (by exact @boundg847) (by decide) (by decide)

def g844p0 : Rule (edge g844) :=
  labelled_rule g844 g846 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inr (.inl 1)]).get
    13 2 (by exact @boundg846) (by exact @boundg9) (by decide) (by decide)

def g849 : Edges 13 := [(0,11), (0,12), (1,0), (1,2), (2,3), (4,1), (5,1), (6,0), (7,6), (8,6), (9,6), (10,6)]

def g850 : Edges 10 := [(0,8), (0,9), (1,2), (3,0), (4,3), (5,3), (6,3), (7,3)]

theorem boundg850 : Universal (edge g850) 12 :=
  combine_pieces g850 g839 g44 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 2 (by exact @boundg839) (by exact @boundg44) (by decide) (by decide)

def g849p1 : Rule (edge g849) :=
  labelled_rule g849 g9 g850 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 12 (by exact @boundg9) (by exact @boundg850) (by decide) (by decide)

def g851 : Edges 12 := [(0,10), (0,11), (1,0), (1,2), (2,3), (4,1), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g852 : Edges 7 := [(0,5), (0,6), (1,0), (1,2), (2,3), (4,1)]

def g852p0 : Rule (edge g852) :=
  labelled_rule g852 g40 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1)]).get
    4 2 (by exact @boundg40) (by exact @boundg9) (by decide) (by decide)

def g853 : Edges 5 := [(0,3), (0,4), (1,0), (2,1)]

def g853p0 : Rule (edge g853) :=
  labelled_rule g853 g7 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0), .inr (.inl 1)]).get
    2 2 (by exact @boundg7) (by exact @boundg9) (by decide) (by decide)

def g853p1 : Rule (edge g853) :=
  labelled_rule g853 g37 g5 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2)]).get
    1 4 (by exact @boundg37) (by exact @boundg5) (by decide) (by decide)

theorem boundg853 : Universal (edge g853) 6 :=
  by_window ([g853p0, g853p1] : List (Rule (edge g853))).get 6 1 2 (by decide) (by decide)

def g852p2 : Rule (edge g852) :=
  labelled_rule g852 g853 g37 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inl 3, .inl 4]).get
    6 1 (by exact @boundg853) (by exact @boundg37) (by decide) (by decide)

def g854 : Edges 6 := [(0,4), (0,5), (1,0), (1,2), (3,1)]

def g854p0 : Rule (edge g854) :=
  labelled_rule g854 g49 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1)]).get
    3 2 (by exact @boundg49) (by exact @boundg9) (by decide) (by decide)

def g855 : Edges 4 := [(0,2), (0,3)]

theorem boundg855 : Universal (edge g855) 4 :=
  combine_pieces g855 g5 g37 ([.inl 0, .inr 0, .inl 1, .inl 2]).get
    4 1 (by exact @boundg5) (by exact @boundg37) (by decide) (by decide)

def g854p1 : Rule (edge g854) :=
  labelled_rule g854 g37 g855 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg37) (by exact @boundg855) (by decide) (by decide)

theorem boundg854 : Universal (edge g854) 7 :=
  by_window ([g854p0, g854p1] : List (Rule (edge g854))).get 7 1 2 (by decide) (by decide)

def g852p3 : Rule (edge g852) :=
  labelled_rule g852 g854 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg854) (by exact @boundg1) (by decide) (by decide)

theorem boundg852 : Universal (edge g852) 8 :=
  by_window ([g852p0, g852p2, g852p3] : List (Rule (edge g852))).get 8 4 0 (by decide) (by decide)

def g851p5 : Rule (edge g851) :=
  labelled_rule g851 g2 g852 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @boundg2) (by exact @boundg852) (by decide) (by decide)

def g851p1 : Rule (edge g851) :=
  labelled_rule g851 g37 g850 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @boundg37) (by exact @boundg850) (by decide) (by decide)

def g856 : Edges 11 := [(0,9), (0,10), (1,0), (1,2), (2,3), (4,0), (5,4), (6,4), (7,4), (8,4)]

def g857 : Edges 8 := [(0,1), (1,2), (4,3), (5,3), (6,3), (7,3)]

theorem boundg857 : Universal (edge g857) 8 :=
  combine_pieces g857 g291 g108 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 3 (by exact @boundg291) (by exact @boundg108) (by decide) (by decide)

def g856p0 : Rule (edge g856) :=
  labelled_rule g856 g857 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1)]).get
    8 2 (by exact @boundg857) (by exact @boundg9) (by decide) (by decide)

def g858 : Edges 6 := [(0,4), (0,5), (1,0), (1,2), (2,3)]

def g858p0 : Rule (edge g858) :=
  labelled_rule g858 g108 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1)]).get
    3 2 (by exact @boundg108) (by exact @boundg9) (by decide) (by decide)

def g859 : Edges 5 := [(0,3), (0,4), (1,0), (1,2)]

theorem boundg859 : Universal (edge g859) 5 :=
  PortSmall.certified g859 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 2, 3, 1, 4]).get, ([0, 3, 4, 1, 2]).get, ([1, 0, 3, 2, 4]).get, ([1, 4, 0, 2, 3]).get, ([3, 2, 0, 1, 4]).get, ([3, 0, 2, 1, 4]).get, ([1, 0, 4, 2, 3]).get, ([2, 1, 4, 0, 3]).get] (by decide) (by decide) (by decide)

def g858p3 : Rule (edge g858) :=
  labelled_rule g858 g859 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    5 0 (by exact @boundg859) (by exact @boundg1) (by decide) (by decide)

theorem boundg858 : Universal (edge g858) 7 :=
  by_window ([g858p0, g858p3] : List (Rule (edge g858))).get 7 3 0 (by decide) (by decide)

def g856p4 : Rule (edge g856) :=
  labelled_rule g856 g2 g858 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg2) (by exact @boundg858) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch
