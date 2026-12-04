import Sumner_PortCases01

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g80 : Edges 10 := [(0,1), (0,3), (1,2), (3,8), (4,3), (4,5), (4,6), (4,7), (9,0)]

def g81 : Edges 10 := [(0,9), (1,0), (2,1), (3,0), (3,4), (5,4), (6,4), (7,4), (8,3)]

noncomputable def middle11grade : Fin 10 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g81) 14 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g81) middle11grade 14 5 7 {0}
    [(1,0,false,0), (3,0,false,0), (4,3,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (2,1,false,0), (8,3,false,0), (9,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g81) (edge g37) middle11grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g82 : Edges 8 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,0)]

theorem boundg82 : Universal (edge g82) 8 :=
  combine_pieces g82 g77 g40 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3]).get
    6 4 (by exact @boundg77) (by exact @boundg40) (by decide) (by decide)

def g80p3 : Rule (edge g80) :=
  labelled_rule g80 g82 g37 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7]).get
    8 1 (by exact @boundg82) (by exact @boundg37) (by decide) (by decide)

def g80p4 : Rule (edge g80) :=
  labelled_rule g80 g1 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg1) (by exact @boundg41) (by decide) (by decide)

def g80p2 : Rule (edge g80) :=
  labelled_rule g80 g78 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 0 (by exact @boundg78) (by exact @boundg1) (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 14 :=
  ScoreSeed.by_scores ([g80p3, g80p4, g80p2] : List (Rule (edge g80))).get 14 6 8 (by decide) (PortOrder.turn_middle (D:=edge g80) (E:=edge g81) (by decide) middle11 (by decide))

def g36p8 : Rule (edge g36) :=
  labelled_rule g36 g1 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg1) (by exact @boundg80) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 15 :=
  ScoreSeed.by_scores ([g36p3, g36p4, g36p2, g36p8] : List (Rule (edge g36))).get 15 6 8 (by decide) middle0

theorem boundg35 : Universal (edge g35) 15 :=
  combine_pieces g35 g36 g2 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 4 (by exact @boundg36) (by exact @boundg2) (by decide) (by decide)

def g34p2 : Rule (edge g34) :=
  labelled_rule g34 g1 g35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 15 (by exact @boundg1) (by exact @boundg35) (by decide) (by decide)

theorem case028385210 : Universal (edge g34) 30 :=
  PortOrder.by_crossing ([g34p2] : List (Rule (edge g34))).get ([] : List (PortOrder.Rule (edge g34))).get 30 15 (by decide) (by decide) (by decide)

def g83 : Edges 7 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1)]

def g84 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

noncomputable def roles028385210 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 7 5 1) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def record028385210 (body : ∀ p,Universal (edge ((PortOrder.forests g37 g83 g84 g37) p)) ((PortOrder.four 1 9 8 1) p)) : PortOrder.Rule (edge g34) :=
  PortOrder.labelled g34 (PortOrder.four 1 7 5 1) (PortOrder.four 1 9 8 1) (PortOrder.four 13 14 8 14) (PortOrder.forests g37 g83 g84 g37) body roles028385210 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g34.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g83 g84 g37) p)) (roles028385210 e.1) (roles028385210 e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry028385210 : PortOrder.Entry where
  id := "c16-028385210"
  tree := g34
  left := 0
  right := 1
  size := (PortOrder.four 1 7 5 1)
  budget := (PortOrder.four 1 9 8 1)
  pieces := (PortOrder.forests g37 g83 g84 g37)
  marked := fun body => PortOrder.on_balanced_arc (record028385210 body) 0 1 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 13 14 8 14) p ≤ 14; decide)
  universal := by exact @case028385210

def g85 : Edges 16 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,14), (9,8), (9,10), (9,11), (12,9), (13,9), (15,0)]

def g86 : Edges 15 := [(0,1), (0,7), (1,6), (7,13), (8,7), (8,9), (8,10), (11,8), (12,8), (14,0)]

def g87 : Edges 11 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (7,4), (8,4), (10,0)]

def g88 : Edges 11 := [(0,10), (1,0), (2,1), (3,0), (3,4), (4,7), (4,8), (5,4), (6,4), (9,3)]

noncomputable def middle12grade : Fin 11 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g88) 14 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g88) middle12grade 14 6 8 {4}
    [(3,4,false,0), (5,4,false,0), (6,4,false,0), (0,3,true,0), (1,0,false,0), (2,1,false,0), (9,3,false,0), (10,0,true,0), (7,4,true,0), (8,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g88) (edge g37) middle12grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g89 : Edges 9 := [(0,1), (1,2), (3,4), (3,5), (6,3), (7,3), (8,0)]

def g90 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

def g90p0 : Rule (edge g90) :=
  labelled_rule g90 g9 g9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1]).get
    2 2 (by exact @boundg9) (by exact @boundg9) (by decide) (by decide)

theorem boundg90 : Universal (edge g90) 7 :=
  by_window ([g90p0] : List (Rule (edge g90))).get 7 2 2 (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 9 :=
  combine_pieces g89 g90 g40 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    7 4 (by exact @boundg90) (by exact @boundg40) (by decide) (by decide)

def g87p3 : Rule (edge g87) :=
  labelled_rule g87 g89 g37 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8]).get
    9 1 (by exact @boundg89) (by exact @boundg37) (by decide) (by decide)

def g91 : Edges 8 := [(0,1), (0,3), (1,2), (3,6), (7,0)]

theorem boundg91 : Universal (edge g91) 8 :=
  combine_pieces g91 g42 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5]).get
    7 2 (by exact @boundg42) (by exact @boundg9) (by decide) (by decide)

def g87p4 : Rule (edge g87) :=
  labelled_rule g87 g9 g91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inr (.inl 6), .inr (.inl 7)]).get
    2 8 (by exact @boundg9) (by exact @boundg91) (by decide) (by decide)

def g92 : Edges 9 := [(0,1), (2,8), (3,2), (3,4), (3,5), (6,3), (7,3)]

def g93 : Edges 7 := [(0,6), (1,0), (1,2), (1,3), (4,1), (5,1)]

def g94 : Edges 4 := [(0,3)]

theorem boundg94 : Universal (edge g94) 4 :=
  combine_pieces g94 g44 g9 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @boundg44) (by exact @boundg9) (by decide) (by decide)

def g93p1 : Rule (edge g93) :=
  labelled_rule g93 g9 g94 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3)]).get
    2 4 (by exact @boundg9) (by exact @boundg94) (by decide) (by decide)

def g95 : Edges 6 := [(0,5), (1,0), (1,2), (1,3), (4,1)]

def g95p1 : Rule (edge g95) :=
  labelled_rule g95 g37 g94 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg37) (by exact @boundg94) (by decide) (by decide)

def g96 : Edges 5 := [(0,4), (1,0), (1,2), (1,3)]

def g96p2 : Rule (edge g96) :=
  labelled_rule g96 g67 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3]).get
    4 0 (by exact @boundg67) (by exact @boundg1) (by decide) (by decide)

noncomputable def a5roles : Fin 5 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 0 1) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g96) :=
  PortOrder.labelled g96 (PortOrder.four 0 2 0 1) (PortOrder.four 0 2 0 1) (PortOrder.four 0 2 0 3)
    (PortOrder.forests g1 g9 g1 g37) (PortOrder.four_bounds g1 g9 g1 g37 (by exact @boundg1) (by exact @boundg9) (by exact @boundg1) (by exact @boundg37))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g96.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g1 g37) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg96 : Universal (edge g96) 7 :=
  PortOrder.by_crossing ([g96p2] : List (Rule (edge g96))).get ([a5] : List (PortOrder.Rule (edge g96))).get 7 3 (by decide) (by decide) (by decide)

def g95p4 : Rule (edge g95) :=
  labelled_rule g95 g1 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 7 (by exact @boundg1) (by exact @boundg96) (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 8 :=
  by_window ([g95p1, g95p4] : List (Rule (edge g95))).get 8 0 4 (by decide) (by decide)

def g93p4 : Rule (edge g93) :=
  labelled_rule g93 g1 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg1) (by exact @boundg95) (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 10 :=
  by_window ([g93p1, g93p4] : List (Rule (edge g93))).get 10 0 4 (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 10 :=
  combine_pieces g92 g93 g44 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 2 (by exact @boundg93) (by exact @boundg44) (by decide) (by decide)

def g87p0 : Rule (edge g87) :=
  labelled_rule g87 g37 g92 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 10 (by exact @boundg37) (by exact @boundg92) (by decide) (by decide)

def g97 : Edges 10 := [(0,1), (0,2), (2,8), (3,2), (3,4), (3,5), (6,3), (7,3), (9,0)]

noncomputable def middle13grade : Fin 10 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g97) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g97) middle13grade 13 5 6 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (0,2,false,0), (1,0,true,0), (6,3,false,0), (8,2,true,0), (9,0,false,0), (7,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g97) (edge g37) middle13grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g98 : Edges 8 := [(0,1), (2,3), (2,4), (5,2), (6,2), (7,0)]

theorem boundg98 : Universal (edge g98) 8 :=
  combine_pieces g98 g90 g49 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2]).get
    7 3 (by exact @boundg90) (by exact @boundg49) (by decide) (by decide)

def g97p2 : Rule (edge g97) :=
  labelled_rule g97 g98 g37 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7]).get
    8 1 (by exact @boundg98) (by exact @boundg37) (by decide) (by decide)

def g99 : Edges 7 := [(0,1), (0,2), (2,5), (6,0)]

theorem boundg99 : Universal (edge g99) 7 :=
  combine_pieces g99 g45 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4]).get
    5 2 (by exact @boundg45) (by exact @boundg9) (by decide) (by decide)

def g97p3 : Rule (edge g97) :=
  labelled_rule g97 g9 g99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6)]).get
    2 7 (by exact @boundg9) (by exact @boundg99) (by decide) (by decide)

def g100 : Edges 8 := [(1,7), (2,1), (2,3), (2,4), (5,2), (6,2)]

theorem boundg100 : Universal (edge g100) 10 :=
  combine_pieces g100 g93 g37 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 1 (by exact @boundg93) (by exact @boundg37) (by decide) (by decide)

def g97p0 : Rule (edge g97) :=
  labelled_rule g97 g37 g100 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 10 (by exact @boundg37) (by exact @boundg100) (by decide) (by decide)

def g101 : Edges 9 := [(0,1), (1,7), (2,1), (2,3), (2,4), (5,2), (6,2), (8,0)]

def g101p2 : Rule (edge g101) :=
  labelled_rule g101 g9 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @boundg9) (by exact @boundg57) (by decide) (by decide)

def g101p5 : Rule (edge g101) :=
  labelled_rule g101 g1 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg54) (by decide) (by decide)

theorem boundg101 : Universal (edge g101) 12 :=
  by_window ([g101p2, g101p5] : List (Rule (edge g101))).get 12 0 6 (by decide) (by decide)

def g97p1 : Rule (edge g97) :=
  labelled_rule g97 g101 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg101) (by exact @boundg1) (by decide) (by decide)

def g102 : Edges 9 := [(0,1), (0,2), (2,7), (3,2), (3,4), (3,5), (6,3), (8,0)]

noncomputable def middle14grade : Fin 9 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g102) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g102) middle14grade 12 5 6 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (0,2,false,0), (1,0,true,0), (7,2,true,0), (8,0,false,0), (6,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g102) (edge g37) middle14grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g103 : Edges 7 := [(0,1), (2,3), (2,4), (5,2), (6,0)]

theorem boundg103 : Universal (edge g103) 7 :=
  combine_pieces g103 g56 g49 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2]).get
    5 3 (by exact @boundg56) (by exact @boundg49) (by decide) (by decide)

def g102p2 : Rule (edge g102) :=
  labelled_rule g102 g103 g37 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6]).get
    7 1 (by exact @boundg103) (by exact @boundg37) (by decide) (by decide)

def g102p3 : Rule (edge g102) :=
  labelled_rule g102 g37 g99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg37) (by exact @boundg99) (by decide) (by decide)

def g102p1 : Rule (edge g102) :=
  labelled_rule g102 g54 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg54) (by exact @boundg1) (by decide) (by decide)

def g104 : Edges 8 := [(0,1), (0,2), (2,6), (3,2), (3,4), (3,5), (7,0)]

noncomputable def middle15grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g104) 11 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g104) middle15grade 11 5 6 {0}
    [(1,0,true,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (7,0,false,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g104) (edge g37) middle15grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g105 : Edges 6 := [(0,1), (2,3), (2,4), (5,0)]

theorem boundg105 : Universal (edge g105) 6 :=
  combine_pieces g105 g5 g49 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inr 2]).get
    4 3 (by exact @boundg5) (by exact @boundg49) (by decide) (by decide)

def g104p2 : Rule (edge g104) :=
  labelled_rule g104 g105 g37 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5]).get
    6 1 (by exact @boundg105) (by exact @boundg37) (by decide) (by decide)

def g104p3 : Rule (edge g104) :=
  labelled_rule g104 g1 g99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg99) (by decide) (by decide)

def g104p1 : Rule (edge g104) :=
  labelled_rule g104 g71 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg71) (by exact @boundg1) (by decide) (by decide)

theorem boundg104 : Universal (edge g104) 11 :=
  ScoreSeed.by_scores ([g104p2, g104p3, g104p1] : List (Rule (edge g104))).get 11 5 6 (by decide) middle15

def g102p6 : Rule (edge g102) :=
  labelled_rule g102 g1 g104 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg1) (by exact @boundg104) (by decide) (by decide)

theorem boundg102 : Universal (edge g102) 12 :=
  ScoreSeed.by_scores ([g102p2, g102p3, g102p1, g102p6] : List (Rule (edge g102))).get 12 5 6 (by decide) middle14

def g97p6 : Rule (edge g97) :=
  labelled_rule g97 g1 g102 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg1) (by exact @boundg102) (by decide) (by decide)

theorem boundg97 : Universal (edge g97) 13 :=
  ScoreSeed.by_scores ([g97p2, g97p3, g97p0, g97p1, g97p6] : List (Rule (edge g97))).get 13 5 6 (by decide) middle13

def g87p2 : Rule (edge g87) :=
  labelled_rule g87 g97 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 0 (by exact @boundg97) (by exact @boundg1) (by decide) (by decide)

def g106 : Edges 10 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (7,4), (8,4)]

noncomputable def middle16grade : Fin 10 → ℕ := ([0, 0, 0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle16 : PortOrder.Middle (edge g106) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g106) middle16grade 13 5 6 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,true,0), (9,3,true,0), (7,4,false,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g106) (edge g37) middle16grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g107 : Edges 8 := [(0,1), (1,2), (3,4), (3,5), (6,3), (7,3)]

def g108 : Edges 3 := [(0,1), (1,2)]

theorem boundg108 : Universal (edge g108) 3 :=
  linear g108 ([0, 1, 2]).get (by decide) (by decide)

theorem boundg107 : Universal (edge g107) 8 :=
  combine_pieces g107 g90 g108 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 3 (by exact @boundg90) (by exact @boundg108) (by decide) (by decide)

def g106p3 : Rule (edge g106) :=
  labelled_rule g106 g107 g37 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0)]).get
    8 1 (by exact @boundg107) (by exact @boundg37) (by decide) (by decide)

def g109 : Edges 7 := [(0,1), (0,3), (1,2), (3,6)]

theorem boundg109 : Universal (edge g109) 7 :=
  combine_pieces g109 g46 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4]).get
    5 2 (by exact @boundg46) (by exact @boundg9) (by decide) (by decide)

def g106p4 : Rule (edge g106) :=
  labelled_rule g106 g9 g109 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inr (.inl 6)]).get
    2 7 (by exact @boundg9) (by exact @boundg109) (by decide) (by decide)

def g106p0 : Rule (edge g106) :=
  labelled_rule g106 g1 g92 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg1) (by exact @boundg92) (by decide) (by decide)

def g110 : Edges 9 := [(0,1), (0,2), (2,8), (3,2), (3,4), (3,5), (6,3), (7,3)]

def g111 : Edges 6 := [(0,1), (0,2), (2,5)]

def g112 : Edges 4 := [(0,1), (0,2), (2,3)]

def g112p1 : Rule (edge g112) :=
  labelled_rule g112 g108 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2]).get
    3 0 (by exact @boundg108) (by exact @boundg1) (by decide) (by decide)

def g112p2 : Rule (edge g112) :=
  labelled_rule g112 g44 g37 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0)]).get
    2 1 (by exact @boundg44) (by exact @boundg37) (by decide) (by decide)

theorem boundg112 : Universal (edge g112) 4 :=
  by_window ([g112p1, g112p2] : List (Rule (edge g112))).get 4 2 0 (by decide) (by decide)

theorem boundg111 : Universal (edge g111) 6 :=
  combine_pieces g111 g112 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3]).get
    4 2 (by exact @boundg112) (by exact @boundg9) (by decide) (by decide)

def g110p3 : Rule (edge g110) :=
  labelled_rule g110 g9 g111 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5)]).get
    2 6 (by exact @boundg9) (by exact @boundg111) (by decide) (by decide)

def g110p0 : Rule (edge g110) :=
  labelled_rule g110 g1 g100 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg100) (by decide) (by decide)

theorem boundg110 : Universal (edge g110) 12 :=
  by_window ([g110p3, g110p0] : List (Rule (edge g110))).get 12 0 6 (by decide) (by decide)

def g106p2 : Rule (edge g106) :=
  labelled_rule g106 g110 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg110) (by exact @boundg1) (by decide) (by decide)

theorem boundg106 : Universal (edge g106) 13 :=
  ScoreSeed.by_scores ([g106p3, g106p4, g106p0, g106p2] : List (Rule (edge g106))).get 13 5 6 (by decide) middle16

def g87p10 : Rule (edge g87) :=
  labelled_rule g87 g1 g106 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ())]).get
    0 13 (by exact @boundg1) (by exact @boundg106) (by decide) (by decide)

theorem boundg87 : Universal (edge g87) 14 :=
  ScoreSeed.by_scores ([g87p3, g87p4, g87p0, g87p2, g87p10] : List (Rule (edge g87))).get 14 5 7 (by decide) (PortOrder.turn_middle (D:=edge g87) (E:=edge g88) (by decide) middle12 (by decide))

theorem boundg86 : Universal (edge g86) 15 :=
  combine_pieces g86 g87 g2 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 4 (by exact @boundg87) (by exact @boundg2) (by decide) (by decide)

def g85p2 : Rule (edge g85) :=
  labelled_rule g85 g1 g86 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 15 (by exact @boundg1) (by exact @boundg86) (by decide) (by decide)

theorem case028385211 : Universal (edge g85) 30 :=
  PortOrder.by_crossing ([g85p2] : List (Rule (edge g85))).get ([] : List (PortOrder.Rule (edge g85))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles028385211 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 7 5 1) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def record028385211 (body : ∀ p,Universal (edge ((PortOrder.forests g37 g93 g84 g37) p)) ((PortOrder.four 1 9 8 1) p)) : PortOrder.Rule (edge g85) :=
  PortOrder.labelled g85 (PortOrder.four 1 7 5 1) (PortOrder.four 1 9 8 1) (PortOrder.four 13 14 8 14) (PortOrder.forests g37 g93 g84 g37) body roles028385211 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g85.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g93 g84 g37) p)) (roles028385211 e.1) (roles028385211 e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry028385211 : PortOrder.Entry where
  id := "c16-028385211"
  tree := g85
  left := 0
  right := 1
  size := (PortOrder.four 1 7 5 1)
  budget := (PortOrder.four 1 9 8 1)
  pieces := (PortOrder.forests g37 g93 g84 g37)
  marked := fun body => PortOrder.on_balanced_arc (record028385211 body) 0 1 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 13 14 8 14) p ≤ 14; decide)
  universal := by exact @case028385211

def g113 : Edges 16 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,14), (9,8), (9,10), (11,9), (12,9), (13,9), (15,0)]

def g114 : Edges 7 := [(0,6), (1,0), (1,2), (3,1), (4,1), (5,1)]

def g115 : Edges 7 := [(0,1), (1,3), (1,4), (1,5), (2,1), (6,0)]

noncomputable def middle17grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle17 : PortOrder.Middle (edge g115) 9 2 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g115) middle17grade 9 2 6 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,false,0), (3,1,true,0), (4,1,true,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g115) (edge g37) middle17grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g116 : Edges 6 := [(0,5), (1,0), (1,2), (3,1), (4,1)]

def g117 : Edges 3 := [(0,2)]

theorem boundg117 : Universal (edge g117) 3 :=
  combine_pieces g117 g44 g37 ([.inl 0, .inr 0, .inl 1]).get
    2 1 (by exact @boundg44) (by exact @boundg37) (by decide) (by decide)

def g116p1 : Rule (edge g116) :=
  labelled_rule g116 g9 g117 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inr (.inl 2)]).get
    2 3 (by exact @boundg9) (by exact @boundg117) (by decide) (by decide)

def g116p3 : Rule (edge g116) :=
  labelled_rule g116 g1 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg59) (by decide) (by decide)

theorem boundg116 : Universal (edge g116) 7 :=
  by_window ([g116p1, g116p3] : List (Rule (edge g116))).get 7 0 3 (by decide) (by decide)

def g114p3 : Rule (edge g114) :=
  labelled_rule g114 g1 g116 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg1) (by exact @boundg116) (by decide) (by decide)

def g118 : Edges 5 := [(0,1), (2,0), (3,0), (4,0)]

def g118p0 : Rule (edge g118) :=
  labelled_rule g118 g25 g37 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1, .inl 2]).get
    3 1 (by exact @boundg25) (by exact @boundg37) (by decide) (by decide)

theorem boundg118 : Universal (edge g118) 7 :=
  by_window ([g118p0] : List (Rule (edge g118))).get 7 3 1 (by decide) (by decide)

def g114p0 : Rule (edge g114) :=
  labelled_rule g114 g118 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0)]).get
    7 1 (by exact @boundg118) (by exact @boundg37) (by decide) (by decide)

def g119 : Edges 6 := [(0,5), (1,0), (2,1), (3,1), (4,1)]

def g119p1 : Rule (edge g119) :=
  labelled_rule g119 g25 g44 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1)]).get
    3 2 (by exact @boundg25) (by exact @boundg44) (by decide) (by decide)

def g120 : Edges 4 := [(1,0), (2,0), (3,0)]

def g120p0 : Rule (edge g120) :=
  labelled_rule g120 g25 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 0 (by exact @boundg25) (by exact @boundg1) (by decide) (by decide)

theorem boundg120 : Universal (edge g120) 6 :=
  by_window ([g120p0] : List (Rule (edge g120))).get 6 3 0 (by decide) (by decide)

def g119p0 : Rule (edge g119) :=
  labelled_rule g119 g120 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0)]).get
    6 1 (by exact @boundg120) (by exact @boundg37) (by decide) (by decide)

theorem boundg119 : Universal (edge g119) 8 :=
  by_window ([g119p1, g119p0] : List (Rule (edge g119))).get 8 3 1 (by decide) (by decide)

def g114p2 : Rule (edge g114) :=
  labelled_rule g114 g119 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg119) (by exact @boundg1) (by decide) (by decide)

theorem boundg114 : Universal (edge g114) 9 :=
  ScoreSeed.by_scores ([g114p3, g114p0, g114p2] : List (Rule (edge g114))).get 9 2 6 (by decide) (PortOrder.turn_middle (D:=edge g114) (E:=edge g115) (by decide) middle17 (by decide))

def g84p0 : Rule (edge g84) :=
  labelled_rule g84 g1 g2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 8 :=
  by_window ([g84p0] : List (Rule (edge g84))).get 8 0 4 (by decide) (by decide)

noncomputable def a6roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 7 5 1) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g113) :=
  PortOrder.labelled g113 (PortOrder.four 1 7 5 1) (PortOrder.four 1 9 8 1) (PortOrder.four 13 14 8 14)
    (PortOrder.forests g37 g114 g84 g37) (PortOrder.four_bounds g37 g114 g84 g37 (by exact @boundg37) (by exact @boundg114) (by exact @boundg84) (by exact @boundg37))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g113.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g114 g84 g37) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked028385212 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 1=y ∧ ∀ u v,edge g113 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a6 0 1 rfl rfl (by decide) R ht x y xy dx dy

def g121 : Edges 15 := [(0,1), (0,7), (1,6), (7,13), (8,7), (8,9), (10,8), (11,8), (12,8), (14,0)]

def g122 : Edges 11 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (6,4), (7,4), (8,4), (10,0)]

def g123 : Edges 9 := [(0,1), (2,8), (3,2), (3,4), (5,3), (6,3), (7,3)]

theorem boundg123 : Universal (edge g123) 9 :=
  combine_pieces g123 g114 g44 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 2 (by exact @boundg114) (by exact @boundg44) (by decide) (by decide)

def g122p0 : Rule (edge g122) :=
  labelled_rule g122 g37 g123 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg37) (by exact @boundg123) (by decide) (by decide)

def g124 : Edges 7 := [(0,1), (0,3), (1,2), (3,5), (6,0)]

theorem boundg124 : Universal (edge g124) 7 :=
  combine_pieces g124 g42 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5]).get
    7 1 (by exact @boundg42) (by exact @boundg37) (by decide) (by decide)

def g122p4 : Rule (edge g122) :=
  labelled_rule g122 g25 g124 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6)]).get
    3 7 (by exact @boundg25) (by exact @boundg124) (by decide) (by decide)

def g125 : Edges 10 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (6,4), (7,4), (8,4)]

def g125p0 : Rule (edge g125) :=
  labelled_rule g125 g1 g123 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg1) (by exact @boundg123) (by decide) (by decide)

def g126 : Edges 6 := [(0,1), (0,3), (1,2), (3,5)]

theorem boundg126 : Universal (edge g126) 6 :=
  combine_pieces g126 g46 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4]).get
    5 1 (by exact @boundg46) (by exact @boundg37) (by decide) (by decide)

def g125p4 : Rule (edge g125) :=
  labelled_rule g125 g25 g126 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5)]).get
    3 6 (by exact @boundg25) (by exact @boundg126) (by decide) (by decide)

theorem boundg125 : Universal (edge g125) 12 :=
  by_window ([g125p0, g125p4] : List (Rule (edge g125))).get 12 0 6 (by decide) (by decide)

def g122p10 : Rule (edge g122) :=
  labelled_rule g122 g1 g125 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ())]).get
    0 12 (by exact @boundg1) (by exact @boundg125) (by decide) (by decide)

theorem boundg122 : Universal (edge g122) 14 :=
  by_window ([g122p0, g122p4, g122p10] : List (Rule (edge g122))).get 14 0 7 (by decide) (by decide)

theorem boundg121 : Universal (edge g121) 15 :=
  combine_pieces g121 g122 g2 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 4 (by exact @boundg122) (by exact @boundg2) (by decide) (by decide)

def g113p2 : Rule (edge g113) :=
  labelled_rule g113 g1 g121 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 15 (by exact @boundg1) (by exact @boundg121) (by decide) (by decide)

def g127 : Edges 14 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,9), (10,8), (11,8), (12,8), (13,0)]

def g128 : Edges 9 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,0)]

noncomputable def middle18grade : Fin 9 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle18 : PortOrder.Middle (edge g128) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g128) middle18grade 14 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (0,1,false,0), (8,0,false,0), (7,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g128) (edge g37) middle18grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g129 : Edges 8 := [(0,1), (1,6), (7,0)]

theorem boundg129 : Universal (edge g129) 8 :=
  combine_pieces g129 g40 g2 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3]).get
    4 4 (by exact @boundg40) (by exact @boundg2) (by decide) (by decide)

def g128p2 : Rule (edge g128) :=
  labelled_rule g128 g1 g129 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg129) (by decide) (by decide)

def g130 : Edges 7 := [(1,2), (1,3), (1,4), (1,5), (6,0)]

theorem boundg130 : Universal (edge g130) 8 :=
  combine_pieces g130 g84 g7 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1]).get
    8 2 (by exact @boundg84) (by exact @boundg7) (by decide) (by decide)

def g128p1 : Rule (edge g128) :=
  labelled_rule g128 g130 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6]).get
    8 1 (by exact @boundg130) (by exact @boundg37) (by decide) (by decide)

def g128p3 : Rule (edge g128) :=
  labelled_rule g128 g74 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @boundg74) (by exact @boundg1) (by decide) (by decide)

theorem boundg128 : Universal (edge g128) 14 :=
  ScoreSeed.by_scores ([g128p2, g128p1, g128p3] : List (Rule (edge g128))).get 14 6 7 (by decide) middle18

theorem boundg127 : Universal (edge g127) 16 :=
  combine_pieces g127 g128 g118 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8]).get
    14 7 (by exact @boundg128) (by exact @boundg118) (by decide) (by decide)

def g113p8 : Rule (edge g113) :=
  labelled_rule g113 g127 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 0), .inl 13]).get
    16 1 (by exact @boundg127) (by exact @boundg37) (by decide) (by decide)

def g131 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,13), (8,7), (8,9), (10,8), (11,8), (12,8), (14,0)]

def g132 : Edges 15 := [(0,14), (1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (7,8), (8,10), (8,11), (8,12), (9,8), (13,7)]

noncomputable def middle19grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0]).get

theorem middle19 : PortOrder.Middle (edge g132) 24 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g132) middle19grade 24 10 14 {8}
    [(7,8,false,0), (10,8,true,0), (9,8,false,0), (0,7,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (13,7,false,0), (6,1,false,0), (14,0,true,0), (11,8,true,0), (12,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g132) (edge g37) middle19grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g133 : Edges 14 := [(0,1), (0,6), (1,5), (6,12), (7,6), (7,8), (9,7), (10,7), (11,7), (13,0)]

theorem boundg133 : Universal (edge g133) 14 :=
  combine_pieces g133 g122 g25 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 3 (by exact @boundg122) (by exact @boundg25) (by decide) (by decide)

def g131p2 : Rule (edge g131) :=
  labelled_rule g131 g1 g133 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg1) (by exact @boundg133) (by decide) (by decide)

def g134 : Edges 13 := [(0,5), (1,2), (1,3), (1,4), (5,11), (6,5), (6,7), (8,6), (9,6), (10,6), (12,0)]

def g135 : Edges 9 := [(0,1), (1,7), (2,1), (2,3), (4,2), (5,2), (6,2), (8,0)]

def g135p2 : Rule (edge g135) :=
  labelled_rule g135 g25 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg25) (by exact @boundg70) (by decide) (by decide)

def g135p0 : Rule (edge g135) :=
  labelled_rule g135 g37 g114 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 9 (by exact @boundg37) (by exact @boundg114) (by decide) (by decide)

theorem boundg135 : Universal (edge g135) 12 :=
  by_window ([g135p2, g135p0] : List (Rule (edge g135))).get 12 1 5 (by decide) (by decide)

theorem boundg134 : Universal (edge g134) 15 :=
  combine_pieces g134 g135 g77 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @boundg135) (by exact @boundg77) (by decide) (by decide)

def g131p1 : Rule (edge g131) :=
  labelled_rule g131 g134 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg134) (by exact @boundg37) (by decide) (by decide)

def g136 : Edges 14 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (9,7), (10,7), (11,7), (13,0)]

noncomputable def middle20grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0]).get

theorem middle20 : PortOrder.Middle (edge g136) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g136) middle20grade 22 9 11 {7}
    [(6,7,true,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (12,6,true,0), (5,1,true,0), (13,0,false,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g136) (edge g37) middle20grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g137 : Edges 12 := [(0,4), (1,2), (1,3), (4,10), (5,4), (5,6), (7,5), (8,5), (9,5), (11,0)]

theorem boundg137 : Universal (edge g137) 13 :=
  combine_pieces g137 g135 g5 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg135) (by exact @boundg5) (by decide) (by decide)

def g136p1 : Rule (edge g136) :=
  labelled_rule g136 g137 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg137) (by exact @boundg37) (by decide) (by decide)

def g138 : Edges 13 := [(0,1), (0,5), (1,4), (5,11), (6,5), (6,7), (8,6), (9,6), (10,6), (12,0)]

theorem boundg138 : Universal (edge g138) 14 :=
  combine_pieces g138 g122 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 2 (by exact @boundg122) (by exact @boundg9) (by decide) (by decide)

def g136p2 : Rule (edge g136) :=
  labelled_rule g136 g1 g138 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg1) (by exact @boundg138) (by decide) (by decide)

def g139 : Edges 10 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,8), (9,0)]

def g140 : Edges 9 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,7), (8,0)]

noncomputable def middle21grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle21 : PortOrder.Middle (edge g140) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g140) middle21grade 12 5 6 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,0,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g140) (edge g37) middle21grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g141 : Edges 7 := [(0,4), (1,0), (1,2), (1,3), (5,6)]

theorem boundg141 : Universal (edge g141) 7 :=
  combine_pieces g141 g96 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    7 2 (by exact @boundg96) (by exact @boundg44) (by decide) (by decide)

def g140p0 : Rule (edge g140) :=
  labelled_rule g140 g37 g141 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg37) (by exact @boundg141) (by decide) (by decide)

def g142 : Edges 7 := [(0,4), (1,2), (1,3), (4,5), (6,0)]

theorem boundg142 : Universal (edge g142) 7 :=
  combine_pieces g142 g5 g40 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3]).get
    4 4 (by exact @boundg5) (by exact @boundg40) (by decide) (by decide)

def g140p1 : Rule (edge g140) :=
  labelled_rule g140 g142 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg142) (by exact @boundg37) (by decide) (by decide)

def g143 : Edges 8 := [(0,1), (0,5), (1,4), (5,6), (7,0)]

theorem boundg143 : Universal (edge g143) 8 :=
  combine_pieces g143 g42 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 2 (by exact @boundg42) (by exact @boundg9) (by decide) (by decide)

def g140p2 : Rule (edge g140) :=
  labelled_rule g140 g1 g143 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg143) (by decide) (by decide)

def g144 : Edges 8 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,6), (7,0)]

noncomputable def middle22grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle22 : PortOrder.Middle (edge g144) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g144) middle22grade 10 4 5 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (3,2,true,0), (6,5,true,0), (7,0,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g144) (edge g37) middle22grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g145 : Edges 6 := [(0,3), (1,0), (1,2), (4,5)]

theorem boundg145 : Universal (edge g145) 6 :=
  combine_pieces g145 g67 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1]).get
    4 2 (by exact @boundg67) (by exact @boundg44) (by decide) (by decide)

def g144p0 : Rule (edge g144) :=
  labelled_rule g144 g37 g145 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg37) (by exact @boundg145) (by decide) (by decide)

def g146 : Edges 6 := [(0,3), (1,2), (3,4), (5,0)]

theorem boundg146 : Universal (edge g146) 6 :=
  combine_pieces g146 g40 g44 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg40) (by exact @boundg44) (by decide) (by decide)

def g144p1 : Rule (edge g144) :=
  labelled_rule g144 g146 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg146) (by exact @boundg37) (by decide) (by decide)

def g147 : Edges 7 := [(0,1), (0,4), (1,3), (4,5), (6,0)]

theorem boundg147 : Universal (edge g147) 7 :=
  combine_pieces g147 g42 g37 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 1 (by exact @boundg42) (by exact @boundg37) (by decide) (by decide)

def g144p2 : Rule (edge g144) :=
  labelled_rule g144 g1 g147 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg147) (by decide) (by decide)

def g148 : Edges 7 := [(0,1), (0,4), (1,3), (2,1), (4,5), (6,0)]

noncomputable def middle23grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle23 : PortOrder.Middle (edge g148) 8 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g148) middle23grade 8 3 4 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (5,4,true,0), (6,0,false,0), (3,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g148) (edge g37) middle23grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g149 : Edges 5 := [(0,2), (1,0), (3,4)]

theorem boundg149 : Universal (edge g149) 5 :=
  combine_pieces g149 g68 g44 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1]).get
    3 2 (by exact @boundg68) (by exact @boundg44) (by decide) (by decide)

def g148p0 : Rule (edge g148) :=
  labelled_rule g148 g37 g149 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg37) (by exact @boundg149) (by decide) (by decide)

def g150 : Edges 5 := [(0,2), (2,3), (4,0)]

theorem boundg150 : Universal (edge g150) 5 :=
  combine_pieces g150 g40 g37 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3]).get
    4 1 (by exact @boundg40) (by exact @boundg37) (by decide) (by decide)

def g148p1 : Rule (edge g148) :=
  labelled_rule g148 g150 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg150) (by exact @boundg37) (by decide) (by decide)

def g148p2 : Rule (edge g148) :=
  labelled_rule g148 g1 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg1) (by exact @boundg42) (by decide) (by decide)

def g151 : Edges 6 := [(0,1), (0,3), (2,1), (3,4), (5,0)]

noncomputable def middle24grade : Fin 6 → ℕ := ([3, 0, 0, 0, 0, 0]).get

theorem middle24 : PortOrder.Middle (edge g151) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g151) middle24grade 7 3 3 {0}
    [(1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,true,0), (5,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g151) (edge g37) middle24grade {0} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch
