import Sumner_PortCases07

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g447p3 : Rule (edge g447) :=
  labelled_rule g447 g1 g430 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg1) (by exact @boundg430) (by decide) (by decide)

theorem boundg447 : Universal (edge g447) 21 :=
  ScoreSeed.by_scores ([g447p7, g447p1, g447p3] : List (Rule (edge g447))).get 21 6 11 (by decide) (PortOrder.turn_middle (D:=edge g447) (E:=edge g448) (by decide) middle88 (by decide))

def g385p6 : Rule (edge g385) :=
  labelled_rule g385 g447 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg447) (by exact @boundg1) (by decide) (by decide)

theorem boundg385 : Universal (edge g385) 24 :=
  ScoreSeed.by_scores ([g385p0, g385p1, g385p3, g385p6] : List (Rule (edge g385))).get 24 9 13 (by decide) middle70

def g378p3 : Rule (edge g378) :=
  labelled_rule g378 g1 g385 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg1) (by exact @boundg385) (by decide) (by decide)

theorem case028387621 : Universal (edge g378) 30 :=
  PortOrder.by_crossing ([g378p8, g378p9, g378p3] : List (Rule (edge g378))).get ([a13] : List (PortOrder.Rule (edge g378))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles028387621 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 6 5 1) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,true),(0 : Fin 6)⟩, .inr ⟨(false,true),(1 : Fin 6)⟩, .inr ⟨(false,true),(2 : Fin 6)⟩, .inr ⟨(false,true),(3 : Fin 6)⟩, .inr ⟨(false,true),(4 : Fin 6)⟩, .inr ⟨(false,true),(5 : Fin 6)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def record028387621 (body : ∀ p,Universal (edge ((PortOrder.forests g9 g379 g291 g37) p)) ((PortOrder.four 2 9 8 1) p)) : PortOrder.Rule (edge g378) :=
  PortOrder.labelled g378 (PortOrder.four 2 6 5 1) (PortOrder.four 2 9 8 1) (PortOrder.four 13 9 14 14) (PortOrder.forests g9 g379 g291 g37) body roles028387621 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g378.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g379 g291 g37) p)) (roles028387621 e.1) (roles028387621 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry028387621 : PortOrder.Entry where
  id := "c16-028387621"
  tree := g378
  left := 0
  right := 1
  size := (PortOrder.four 2 6 5 1)
  budget := (PortOrder.four 2 9 8 1)
  pieces := (PortOrder.forests g9 g379 g291 g37)
  marked := fun body => PortOrder.on_balanced_arc (record028387621 body) 0 1 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 13 9 14 14) p ≤ 14; decide)
  universal := by exact @case028387621

def g450 : Edges 16 := [(0,1), (0,8), (1,7), (2,1), (3,2), (4,2), (5,2), (6,2), (9,8), (9,10), (11,9), (12,9), (13,9), (14,0), (15,0)]

def g451 : Edges 6 := [(1,0), (1,2), (3,1), (4,1), (5,1)]

def g451p1 : Rule (edge g451) :=
  labelled_rule g451 g25 g9 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inl 2]).get
    3 2 (by exact @boundg25) (by exact @boundg9) (by decide) (by decide)

theorem boundg451 : Universal (edge g451) 9 :=
  by_window ([g451p1] : List (Rule (edge g451))).get 9 3 2 (by decide) (by decide)

noncomputable def a14roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 6 5 1) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,true),(0 : Fin 6)⟩, .inr ⟨(false,true),(1 : Fin 6)⟩, .inr ⟨(false,true),(2 : Fin 6)⟩, .inr ⟨(false,true),(3 : Fin 6)⟩, .inr ⟨(false,true),(4 : Fin 6)⟩, .inr ⟨(false,true),(5 : Fin 6)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a14 : PortOrder.Rule (edge g450) :=
  PortOrder.labelled g450 (PortOrder.four 2 6 5 1) (PortOrder.four 2 9 8 1) (PortOrder.four 13 9 14 14)
    (PortOrder.forests g9 g451 g291 g37) (PortOrder.four_bounds g9 g451 g291 g37 (by exact @boundg9) (by exact @boundg451) (by exact @boundg291) (by exact @boundg37))
    a14roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g450.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g451 g291 g37) p)) (a14roles e.1) (a14roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked028387622 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 1=y ∧ ∀ u v,edge g450 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a14 0 1 rfl rfl (by decide) R ht x y xy dx dy

def g452 : Edges 15 := [(0,1), (1,7), (2,1), (3,2), (4,2), (5,2), (6,2), (8,9), (10,8), (11,8), (12,8), (13,0), (14,0)]

theorem boundg452 : Universal (edge g452) 17 :=
  combine_pieces g452 g381 g118 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8, .inl 9]).get
    14 7 (by exact @boundg381) (by exact @boundg118) (by decide) (by decide)

def g450p8 : Rule (edge g450) :=
  labelled_rule g450 g452 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg452) (by exact @boundg1) (by decide) (by decide)

def g453 : Edges 13 := [(0,6), (1,0), (2,1), (3,1), (4,1), (5,1), (8,7), (8,9), (10,8), (11,8), (12,8)]

theorem boundg453 : Universal (edge g453) 16 :=
  combine_pieces g453 g298 g451 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 9 (by exact @boundg298) (by exact @boundg451) (by decide) (by decide)

def g450p0 : Rule (edge g450) :=
  labelled_rule g450 g9 g453 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1]).get
    2 16 (by exact @boundg9) (by exact @boundg453) (by decide) (by decide)

def g454 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (3,2), (4,2), (5,2), (8,7), (8,9), (10,8), (11,8), (12,8), (13,0), (14,0)]

def g455 : Edges 15 := [(0,13), (0,14), (1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (8,10), (8,11), (8,12), (9,8)]

noncomputable def middle89grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0]).get

theorem middle89 : PortOrder.Middle (edge g455) 24 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g455) middle89grade 24 10 14 {8}
    [(7,8,false,0), (10,8,true,0), (9,8,false,0), (0,7,true,0), (13,0,true,0), (1,0,false,0), (2,1,true,0), (6,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (14,0,true,0), (11,8,true,0), (12,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g455) (edge g37) middle89grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g456 : Edges 12 := [(0,5), (1,0), (2,1), (3,1), (4,1), (7,6), (7,8), (9,7), (10,7), (11,7)]

theorem boundg456 : Universal (edge g456) 14 :=
  combine_pieces g456 g451 g119 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 8 (by exact @boundg451) (by exact @boundg119) (by decide) (by decide)

def g454p0 : Rule (edge g454) :=
  labelled_rule g454 g9 g456 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1]).get
    2 14 (by exact @boundg9) (by exact @boundg456) (by decide) (by decide)

def g457 : Edges 13 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (8,6), (9,6), (10,6), (11,0), (12,0)]

def g458 : Edges 9 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (8,0)]

def g459 : Edges 5 := [(0,1), (3,0), (4,0)]

theorem boundg459 : Universal (edge g459) 5 :=
  combine_pieces g459 g241 g37 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3]).get
    5 1 (by exact @boundg241) (by exact @boundg37) (by decide) (by decide)

def g458p2 : Rule (edge g458) :=
  labelled_rule g458 g25 g459 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg25) (by exact @boundg459) (by decide) (by decide)

def g458p0 : Rule (edge g458) :=
  labelled_rule g458 g9 g451 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 9 (by exact @boundg9) (by exact @boundg451) (by decide) (by decide)

theorem boundg458 : Universal (edge g458) 13 :=
  by_window ([g458p2, g458p0] : List (Rule (edge g458))).get 13 2 5 (by decide) (by decide)

theorem boundg457 : Universal (edge g457) 15 :=
  combine_pieces g457 g458 g120 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @boundg458) (by exact @boundg120) (by decide) (by decide)

def g454p1 : Rule (edge g454) :=
  labelled_rule g454 g457 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg457) (by exact @boundg37) (by decide) (by decide)

def g460 : Edges 14 := [(0,1), (0,6), (1,5), (2,1), (3,2), (4,2), (7,6), (7,8), (9,7), (10,7), (11,7), (12,0), (13,0)]

noncomputable def middle90grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0]).get

theorem middle90 : PortOrder.Middle (edge g460) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g460) middle90grade 22 9 11 {7}
    [(6,7,true,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (0,6,false,0), (1,0,true,0), (12,0,false,0), (5,1,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (13,0,false,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g460) (edge g37) middle90grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g461 : Edges 11 := [(0,4), (1,0), (2,1), (3,1), (6,5), (6,7), (8,6), (9,6), (10,6)]

theorem boundg461 : Universal (edge g461) 12 :=
  combine_pieces g461 g451 g245 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 6 (by exact @boundg451) (by exact @boundg245) (by decide) (by decide)

def g460p0 : Rule (edge g460) :=
  labelled_rule g460 g9 g461 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 12 (by exact @boundg9) (by exact @boundg461) (by decide) (by decide)

def g462 : Edges 12 := [(0,4), (2,1), (3,1), (5,4), (5,6), (7,5), (8,5), (9,5), (10,0), (11,0)]

theorem boundg462 : Universal (edge g462) 13 :=
  combine_pieces g462 g458 g14 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 4 (by exact @boundg458) (by exact @boundg14) (by decide) (by decide)

def g460p1 : Rule (edge g460) :=
  labelled_rule g460 g462 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg462) (by exact @boundg37) (by decide) (by decide)

def g463 : Edges 13 := [(0,1), (0,5), (1,4), (2,1), (3,2), (6,5), (6,7), (8,6), (9,6), (10,6), (11,0), (12,0)]

noncomputable def middle91grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0]).get

theorem middle91 : PortOrder.Middle (edge g463) 19 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g463) middle91grade 19 6 9 {6}
    [(5,6,true,0), (8,6,false,0), (9,6,false,0), (10,6,false,0), (0,5,false,0), (1,0,true,0), (4,1,true,0), (11,0,false,0), (2,1,false,0), (3,2,false,0), (12,0,false,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g463) (edge g37) middle91grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g464 : Edges 10 := [(0,3), (1,0), (2,1), (5,4), (5,6), (7,5), (8,5), (9,5)]

theorem boundg464 : Universal (edge g464) 10 :=
  combine_pieces g464 g451 g62 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 4 (by exact @boundg451) (by exact @boundg62) (by decide) (by decide)

def g463p0 : Rule (edge g463) :=
  labelled_rule g463 g9 g464 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 10 (by exact @boundg9) (by exact @boundg464) (by decide) (by decide)

def g465 : Edges 12 := [(0,1), (1,4), (2,1), (3,2), (5,6), (7,5), (8,5), (9,5), (10,0), (11,0)]

theorem boundg465 : Universal (edge g465) 13 :=
  combine_pieces g465 g118 g331 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6]).get
    7 8 (by exact @boundg118) (by exact @boundg331) (by decide) (by decide)

def g463p5 : Rule (edge g463) :=
  labelled_rule g463 g465 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg465) (by exact @boundg1) (by decide) (by decide)

def g466 : Edges 12 := [(0,1), (0,4), (1,3), (2,1), (5,4), (5,6), (7,5), (8,5), (9,5), (10,0), (11,0)]

noncomputable def middle92grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle92 : PortOrder.Middle (edge g466) 17 5 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g466) middle92grade 17 5 8 {5}
    [(4,5,true,0), (7,5,false,0), (8,5,false,0), (0,4,false,0), (1,0,true,0), (3,1,true,0), (9,5,false,0), (10,0,false,0), (2,1,false,0), (11,0,false,0), (6,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g466) (edge g37) middle92grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g467 : Edges 9 := [(0,2), (1,0), (4,3), (4,5), (6,4), (7,4), (8,4)]

theorem boundg467 : Universal (edge g467) 9 :=
  combine_pieces g467 g451 g68 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 3 (by exact @boundg451) (by exact @boundg68) (by decide) (by decide)

def g466p0 : Rule (edge g466) :=
  labelled_rule g466 g9 g467 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 9 (by exact @boundg9) (by exact @boundg467) (by decide) (by decide)

def g468 : Edges 11 := [(0,1), (1,3), (2,1), (4,5), (6,4), (7,4), (8,4), (9,0), (10,0)]

theorem boundg468 : Universal (edge g468) 12 :=
  combine_pieces g468 g118 g333 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 7 (by exact @boundg118) (by exact @boundg333) (by decide) (by decide)

def g466p4 : Rule (edge g466) :=
  labelled_rule g466 g468 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg468) (by exact @boundg1) (by decide) (by decide)

def g469 : Edges 11 := [(0,1), (0,3), (1,2), (4,3), (4,5), (6,4), (7,4), (8,4), (9,0), (10,0)]

def g470 : Edges 7 := [(0,1), (0,3), (1,2), (5,0), (6,0)]

theorem boundg470 : Universal (edge g470) 7 :=
  combine_pieces g470 g294 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5]).get
    7 1 (by exact @boundg294) (by exact @boundg37) (by decide) (by decide)

def g469p4 : Rule (edge g469) :=
  labelled_rule g469 g25 g470 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6)]).get
    3 7 (by exact @boundg25) (by exact @boundg470) (by decide) (by decide)

def g471 : Edges 10 := [(0,1), (0,3), (1,2), (4,3), (4,5), (6,4), (7,4), (8,4), (9,0)]

def g472 : Edges 6 := [(0,1), (0,3), (1,2), (5,0)]

theorem boundg472 : Universal (edge g472) 6 :=
  combine_pieces g472 g296 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4]).get
    5 1 (by exact @boundg296) (by exact @boundg37) (by decide) (by decide)

def g471p4 : Rule (edge g471) :=
  labelled_rule g471 g25 g472 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5)]).get
    3 6 (by exact @boundg25) (by exact @boundg472) (by decide) (by decide)

def g473 : Edges 8 := [(0,1), (3,2), (3,4), (5,3), (6,3), (7,3)]

theorem boundg473 : Universal (edge g473) 9 :=
  combine_pieces g473 g451 g44 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 2 (by exact @boundg451) (by exact @boundg44) (by decide) (by decide)

def g471p0 : Rule (edge g471) :=
  labelled_rule g471 g37 g473 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 9 (by exact @boundg37) (by exact @boundg473) (by decide) (by decide)

theorem boundg471 : Universal (edge g471) 13 :=
  by_window ([g471p4, g471p0] : List (Rule (edge g471))).get 13 1 6 (by decide) (by decide)

def g469p9 : Rule (edge g469) :=
  labelled_rule g469 g1 g471 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 13 (by exact @boundg1) (by exact @boundg471) (by decide) (by decide)

def g469p0 : Rule (edge g469) :=
  labelled_rule g469 g9 g473 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 9 (by exact @boundg9) (by exact @boundg473) (by decide) (by decide)

theorem boundg469 : Universal (edge g469) 15 :=
  by_window ([g469p4, g469p9, g469p0] : List (Rule (edge g469))).get 15 0 7 (by decide) (by decide)

def g466p2 : Rule (edge g466) :=
  labelled_rule g466 g1 g469 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg1) (by exact @boundg469) (by decide) (by decide)

theorem boundg466 : Universal (edge g466) 17 :=
  ScoreSeed.by_scores ([g466p0, g466p4, g466p2] : List (Rule (edge g466))).get 17 5 8 (by decide) middle92

def g463p3 : Rule (edge g463) :=
  labelled_rule g463 g1 g466 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg1) (by exact @boundg466) (by decide) (by decide)

theorem boundg463 : Universal (edge g463) 19 :=
  ScoreSeed.by_scores ([g463p0, g463p5, g463p3] : List (Rule (edge g463))).get 19 6 9 (by decide) middle91

def g460p3 : Rule (edge g460) :=
  labelled_rule g460 g1 g463 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg1) (by exact @boundg463) (by decide) (by decide)

def g474 : Edges 13 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,5), (6,7), (8,6), (9,6), (10,6), (11,0), (12,0)]

noncomputable def middle93grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0]).get

theorem middle93 : PortOrder.Middle (edge g474) 20 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g474) middle93grade 20 7 10 {6}
    [(5,6,true,0), (8,6,false,0), (9,6,false,0), (10,6,false,0), (0,5,false,0), (1,0,true,0), (11,0,false,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (12,0,false,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g474) (edge g37) middle93grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g475 : Edges 10 := [(1,0), (2,1), (3,1), (5,4), (5,6), (7,5), (8,5), (9,5)]

theorem boundg475 : Universal (edge g475) 11 :=
  combine_pieces g475 g451 g252 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 5 (by exact @boundg451) (by exact @boundg252) (by decide) (by decide)

def g474p0 : Rule (edge g474) :=
  labelled_rule g474 g9 g475 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 11 (by exact @boundg9) (by exact @boundg475) (by decide) (by decide)

def g474p1 : Rule (edge g474) :=
  labelled_rule g474 g462 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg462) (by exact @boundg1) (by decide) (by decide)

def g476 : Edges 12 := [(0,1), (0,4), (2,1), (3,2), (5,4), (5,6), (7,5), (8,5), (9,5), (10,0), (11,0)]

noncomputable def middle94grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle94 : PortOrder.Middle (edge g476) 17 5 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g476) middle94grade 17 5 8 {5}
    [(4,5,true,0), (7,5,false,0), (8,5,false,0), (0,4,false,0), (1,0,true,0), (9,5,false,0), (10,0,false,0), (2,1,false,0), (3,2,false,0), (11,0,false,0), (6,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g476) (edge g37) middle94grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g477 : Edges 9 := [(1,0), (2,1), (4,3), (4,5), (6,4), (7,4), (8,4)]

theorem boundg477 : Universal (edge g477) 9 :=
  combine_pieces g477 g451 g193 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 3 (by exact @boundg451) (by exact @boundg193) (by decide) (by decide)

def g476p0 : Rule (edge g476) :=
  labelled_rule g476 g9 g477 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 9 (by exact @boundg9) (by exact @boundg477) (by decide) (by decide)

def g478 : Edges 11 := [(0,1), (2,1), (3,2), (4,5), (6,4), (7,4), (8,4), (9,0), (10,0)]

theorem boundg478 : Universal (edge g478) 12 :=
  combine_pieces g478 g118 g357 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 7 (by exact @boundg118) (by exact @boundg357) (by decide) (by decide)

def g476p4 : Rule (edge g476) :=
  labelled_rule g476 g478 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg478) (by exact @boundg1) (by decide) (by decide)

def g479 : Edges 11 := [(0,1), (0,3), (2,1), (4,3), (4,5), (6,4), (7,4), (8,4), (9,0), (10,0)]

def g480 : Edges 7 := [(0,1), (0,3), (2,1), (5,0), (6,0)]

theorem boundg480 : Universal (edge g480) 7 :=
  combine_pieces g480 g352 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5]).get
    7 1 (by exact @boundg352) (by exact @boundg37) (by decide) (by decide)

def g479p4 : Rule (edge g479) :=
  labelled_rule g479 g25 g480 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6)]).get
    3 7 (by exact @boundg25) (by exact @boundg480) (by decide) (by decide)

def g481 : Edges 10 := [(0,1), (0,3), (2,1), (4,3), (4,5), (6,4), (7,4), (8,4), (9,0)]

def g482 : Edges 6 := [(0,1), (0,3), (2,1), (5,0)]

theorem boundg482 : Universal (edge g482) 6 :=
  combine_pieces g482 g314 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4]).get
    5 1 (by exact @boundg314) (by exact @boundg37) (by decide) (by decide)

def g481p4 : Rule (edge g481) :=
  labelled_rule g481 g25 g482 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5)]).get
    3 6 (by exact @boundg25) (by exact @boundg482) (by decide) (by decide)

def g483 : Edges 8 := [(1,0), (3,2), (3,4), (5,3), (6,3), (7,3)]

theorem boundg483 : Universal (edge g483) 9 :=
  combine_pieces g483 g451 g7 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 2 (by exact @boundg451) (by exact @boundg7) (by decide) (by decide)

def g481p0 : Rule (edge g481) :=
  labelled_rule g481 g37 g483 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 9 (by exact @boundg37) (by exact @boundg483) (by decide) (by decide)

theorem boundg481 : Universal (edge g481) 13 :=
  by_window ([g481p4, g481p0] : List (Rule (edge g481))).get 13 1 6 (by decide) (by decide)

def g479p9 : Rule (edge g479) :=
  labelled_rule g479 g1 g481 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 13 (by exact @boundg1) (by exact @boundg481) (by decide) (by decide)

def g479p0 : Rule (edge g479) :=
  labelled_rule g479 g9 g483 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 9 (by exact @boundg9) (by exact @boundg483) (by decide) (by decide)

theorem boundg479 : Universal (edge g479) 15 :=
  by_window ([g479p4, g479p9, g479p0] : List (Rule (edge g479))).get 15 0 7 (by decide) (by decide)

def g476p3 : Rule (edge g476) :=
  labelled_rule g476 g1 g479 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg1) (by exact @boundg479) (by decide) (by decide)

theorem boundg476 : Universal (edge g476) 17 :=
  ScoreSeed.by_scores ([g476p0, g476p4, g476p3] : List (Rule (edge g476))).get 17 5 8 (by decide) middle94

def g474p3 : Rule (edge g474) :=
  labelled_rule g474 g1 g476 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg1) (by exact @boundg476) (by decide) (by decide)

theorem boundg474 : Universal (edge g474) 20 :=
  ScoreSeed.by_scores ([g474p0, g474p1, g474p3] : List (Rule (edge g474))).get 20 7 10 (by decide) middle93

def g460p5 : Rule (edge g460) :=
  labelled_rule g460 g474 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg474) (by exact @boundg1) (by decide) (by decide)

theorem boundg460 : Universal (edge g460) 22 :=
  ScoreSeed.by_scores ([g460p0, g460p1, g460p3, g460p5] : List (Rule (edge g460))).get 22 9 11 (by decide) middle90

def g454p3 : Rule (edge g454) :=
  labelled_rule g454 g1 g460 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg1) (by exact @boundg460) (by decide) (by decide)

def g484 : Edges 14 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (9,7), (10,7), (11,7), (12,0), (13,0)]

noncomputable def middle95grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0]).get

theorem middle95 : PortOrder.Middle (edge g484) 22 7 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g484) middle95grade 22 7 11 {7}
    [(6,7,true,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (0,6,false,0), (1,0,true,0), (12,0,false,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (13,0,false,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g484) (edge g37) middle95grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g485 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (8,6), (9,6), (10,6)]

theorem boundg485 : Universal (edge g485) 13 :=
  combine_pieces g485 g451 g284 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 7 (by exact @boundg451) (by exact @boundg284) (by decide) (by decide)

def g484p0 : Rule (edge g484) :=
  labelled_rule g484 g9 g485 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg9) (by exact @boundg485) (by decide) (by decide)

def g484p1 : Rule (edge g484) :=
  labelled_rule g484 g457 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg457) (by exact @boundg1) (by decide) (by decide)

def g484p3 : Rule (edge g484) :=
  labelled_rule g484 g1 g474 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg1) (by exact @boundg474) (by decide) (by decide)

def g486 : Edges 10 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (8,0), (9,0)]

theorem boundg486 : Universal (edge g486) 12 :=
  combine_pieces g486 g371 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7, .inl 8]).get
    12 1 (by exact @boundg371) (by exact @boundg37) (by decide) (by decide)

def g484p7 : Rule (edge g484) :=
  labelled_rule g484 g25 g486 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9)]).get
    3 12 (by exact @boundg25) (by exact @boundg486) (by decide) (by decide)

theorem boundg484 : Universal (edge g484) 22 :=
  ScoreSeed.by_scores ([g484p0, g484p1, g484p3, g484p7] : List (Rule (edge g484))).get 22 7 11 (by decide) middle95

def g454p6 : Rule (edge g454) :=
  labelled_rule g454 g484 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg484) (by exact @boundg1) (by decide) (by decide)

theorem boundg454 : Universal (edge g454) 24 :=
  ScoreSeed.by_scores ([g454p0, g454p1, g454p3, g454p6] : List (Rule (edge g454))).get 24 9 13 (by decide) (PortOrder.turn_middle (D:=edge g454) (E:=edge g455) (by decide) middle89 (by decide))

def g450p3 : Rule (edge g450) :=
  labelled_rule g450 g1 g454 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg1) (by exact @boundg454) (by decide) (by decide)

def g450p2 : Rule (edge g450) :=
  labelled_rule g450 g2 g469 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 15 (by exact @boundg2) (by exact @boundg469) (by decide) (by decide)

theorem case028387622 : Universal (edge g450) 30 :=
  PortOrder.by_crossing ([g450p8, g450p0, g450p3, g450p2] : List (Rule (edge g450))).get ([a14] : List (PortOrder.Rule (edge g450))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles028387622 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 6 5 1) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,true),(0 : Fin 6)⟩, .inr ⟨(false,true),(1 : Fin 6)⟩, .inr ⟨(false,true),(2 : Fin 6)⟩, .inr ⟨(false,true),(3 : Fin 6)⟩, .inr ⟨(false,true),(4 : Fin 6)⟩, .inr ⟨(false,true),(5 : Fin 6)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def record028387622 (body : ∀ p,Universal (edge ((PortOrder.forests g9 g451 g291 g37) p)) ((PortOrder.four 2 9 8 1) p)) : PortOrder.Rule (edge g450) :=
  PortOrder.labelled g450 (PortOrder.four 2 6 5 1) (PortOrder.four 2 9 8 1) (PortOrder.four 13 9 14 14) (PortOrder.forests g9 g451 g291 g37) body roles028387622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g450.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g451 g291 g37) p)) (roles028387622 e.1) (roles028387622 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry028387622 : PortOrder.Entry where
  id := "c16-028387622"
  tree := g450
  left := 0
  right := 1
  size := (PortOrder.four 2 6 5 1)
  budget := (PortOrder.four 2 9 8 1)
  pieces := (PortOrder.forests g9 g451 g291 g37)
  marked := fun body => PortOrder.on_balanced_arc (record028387622 body) 0 1 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 13 9 14 14) p ≤ 14; decide)
  universal := by exact @case028387622

def g487 : Edges 16 := [(0,14), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1), (8,0), (8,9), (9,10), (9,11), (12,9), (13,9), (15,0)]

def g488 : Edges 7 := [(0,1), (1,2), (1,3), (4,1), (5,1)]

def g489 : Edges 6 := [(0,1), (1,2), (1,3), (4,1), (5,1)]

def g489p1 : Rule (edge g489) :=
  labelled_rule g489 g25 g9 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2]).get
    3 2 (by exact @boundg25) (by exact @boundg9) (by decide) (by decide)

theorem boundg489 : Universal (edge g489) 9 :=
  by_window ([g489p1] : List (Rule (edge g489))).get 9 3 2 (by decide) (by decide)

theorem boundg488 : Universal (edge g488) 9 :=
  combine_pieces g488 g489 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    9 1 (by exact @boundg489) (by exact @boundg37) (by decide) (by decide)

noncomputable def a15roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 5 7 1) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

noncomputable def a15 : PortOrder.Rule (edge g487) :=
  PortOrder.labelled g487 (PortOrder.four 1 5 7 1) (PortOrder.four 1 8 9 1) (PortOrder.four 13 8 14 14)
    (PortOrder.forests g37 g291 g488 g37) (PortOrder.four_bounds g37 g291 g488 g37 (by exact @boundg37) (by exact @boundg291) (by exact @boundg488) (by exact @boundg37))
    a15roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g487.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g291 g488 g37) p)) (a15roles e.1) (a15roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked028388366 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 1=x ∧ f 0=y ∧ ∀ u v,edge g487 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a15 1 0 rfl rfl (by decide) R ht x y xy dx dy

def g490 : Edges 15 := [(0,13), (1,0), (6,1), (7,0), (7,8), (8,9), (8,10), (11,8), (12,8), (14,0)]

def g491 : Edges 11 := [(0,9), (1,0), (2,1), (3,0), (3,4), (4,5), (4,6), (7,4), (8,4), (10,0)]

def g492 : Edges 11 := [(0,1), (0,3), (0,10), (1,2), (4,3), (4,7), (4,8), (5,4), (6,4), (9,0)]

noncomputable def middle96grade : Fin 11 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle96 : PortOrder.Middle (edge g492) 15 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g492) middle96grade 15 5 7 {4}
    [(3,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (10,0,true,0), (2,1,true,0), (8,4,true,0), (5,4,false,0), (6,4,false,0), (9,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g492) (edge g37) middle96grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g493 : Edges 9 := [(1,0), (2,3), (3,4), (3,5), (6,3), (7,3)]

theorem boundg493 : Universal (edge g493) 9 :=
  combine_pieces g493 g489 g353 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 2]).get
    9 3 (by exact @boundg489) (by exact @boundg353) (by decide) (by decide)

def g491p0 : Rule (edge g491) :=
  labelled_rule g491 g493 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8]).get
    9 1 (by exact @boundg493) (by exact @boundg37) (by decide) (by decide)

def g494 : Edges 10 := [(0,8), (1,0), (2,1), (3,4), (3,5), (6,3), (7,3), (9,0)]

def g495 : Edges 5 := [(0,3), (1,0), (2,1), (4,0)]

theorem boundg495 : Universal (edge g495) 5 :=
  PortSmall.certified g495 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 4, 3, 2, 0]).get, ([1, 3, 2, 4, 0]).get, ([3, 1, 0, 4, 2]).get] (by decide) (by decide) (by decide)

theorem boundg494 : Universal (edge g494) 10 :=
  combine_pieces g494 g90 g495 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 5 (by exact @boundg90) (by exact @boundg495) (by decide) (by decide)

def g491p3 : Rule (edge g491) :=
  labelled_rule g491 g1 g494 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg494) (by decide) (by decide)

def g496 : Edges 8 := [(0,6), (1,0), (2,1), (3,0), (7,0)]

def g497 : Edges 6 := [(0,4), (1,0), (2,1), (3,0), (5,0)]

def g498 : Edges 4 := [(1,0)]

theorem boundg498 : Universal (edge g498) 4 :=
  combine_pieces g498 g7 g9 ([.inl 0, .inl 1, .inr 0, .inr 1]).get
    2 2 (by exact @boundg7) (by exact @boundg9) (by decide) (by decide)

def g497p0 : Rule (edge g497) :=
  labelled_rule g497 g498 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inl 3]).get
    4 1 (by exact @boundg498) (by exact @boundg37) (by decide) (by decide)

def g499 : Edges 5 := [(1,0), (2,1), (3,0), (4,0)]

def g500 : Edges 4 := [(1,0), (2,1), (3,0)]

def g500p1 : Rule (edge g500) :=
  labelled_rule g500 g37 g7 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1)]).get
    1 2 (by exact @boundg37) (by exact @boundg7) (by decide) (by decide)

def g500p3 : Rule (edge g500) :=
  labelled_rule g500 g1 g193 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ())]).get
    0 3 (by exact @boundg1) (by exact @boundg193) (by decide) (by decide)

theorem boundg500 : Universal (edge g500) 4 :=
  by_window ([g500p1, g500p3] : List (Rule (edge g500))).get 4 0 2 (by decide) (by decide)

def g499p3 : Rule (edge g499) :=
  labelled_rule g499 g1 g500 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3)]).get
    0 4 (by exact @boundg1) (by exact @boundg500) (by decide) (by decide)

noncomputable def a16roles : Fin 5 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 0 2 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def a16 : PortOrder.Rule (edge g499) :=
  PortOrder.labelled g499 (PortOrder.four 1 0 2 0) (PortOrder.four 1 0 2 0) (PortOrder.four 3 0 2 0)
    (PortOrder.forests g37 g1 g9 g1) (PortOrder.four_bounds g37 g1 g9 g1 (by exact @boundg37) (by exact @boundg1) (by exact @boundg9) (by exact @boundg1))
    a16roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g499.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g1 g9 g1) p)) (a16roles e.1) (a16roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg499 : Universal (edge g499) 7 :=
  PortOrder.by_crossing ([g499p3] : List (Rule (edge g499))).get ([a16] : List (PortOrder.Rule (edge g499))).get 7 3 (by decide) (by decide) (by decide)

def g497p4 : Rule (edge g497) :=
  labelled_rule g497 g499 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    7 0 (by exact @boundg499) (by exact @boundg1) (by decide) (by decide)

theorem boundg497 : Universal (edge g497) 8 :=
  by_window ([g497p0, g497p4] : List (Rule (edge g497))).get 8 4 0 (by decide) (by decide)

theorem boundg496 : Universal (edge g496) 8 :=
  combine_pieces g496 g497 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5]).get
    8 2 (by exact @boundg497) (by exact @boundg9) (by decide) (by decide)

def g491p4 : Rule (edge g491) :=
  labelled_rule g491 g496 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 2 (by exact @boundg496) (by exact @boundg9) (by decide) (by decide)

def g501 : Edges 10 := [(1,0), (2,1), (3,0), (3,4), (4,5), (4,6), (7,4), (8,4), (9,0)]

def g501p0 : Rule (edge g501) :=
  labelled_rule g501 g493 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg493) (by exact @boundg1) (by decide) (by decide)

def g502 : Edges 7 := [(1,0), (2,1), (3,0), (6,0)]

theorem boundg502 : Universal (edge g502) 7 :=
  combine_pieces g502 g499 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4]).get
    7 2 (by exact @boundg499) (by exact @boundg9) (by decide) (by decide)

def g501p4 : Rule (edge g501) :=
  labelled_rule g501 g502 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6]).get
    7 2 (by exact @boundg502) (by exact @boundg9) (by decide) (by decide)

theorem boundg501 : Universal (edge g501) 14 :=
  by_window ([g501p0, g501p4] : List (Rule (edge g501))).get 14 7 0 (by decide) (by decide)

def g491p9 : Rule (edge g491) :=
  labelled_rule g491 g501 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9]).get
    14 0 (by exact @boundg501) (by exact @boundg1) (by decide) (by decide)

theorem boundg491 : Universal (edge g491) 15 :=
  ScoreSeed.by_scores ([g491p0, g491p3, g491p4, g491p9] : List (Rule (edge g491))).get 15 7 9 (by decide) (PortOrder.turn_middle (D:=edge g491) (E:=edge g492) (by decide) middle96 (by decide))

theorem boundg490 : Universal (edge g490) 15 :=
  combine_pieces g490 g491 g2 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 4 (by exact @boundg491) (by exact @boundg2) (by decide) (by decide)

def g487p2 : Rule (edge g487) :=
  labelled_rule g487 g490 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    15 0 (by exact @boundg490) (by exact @boundg1) (by decide) (by decide)

theorem case028388366 : Universal (edge g487) 30 :=
  PortOrder.by_crossing ([g487p2] : List (Rule (edge g487))).get ([a15] : List (PortOrder.Rule (edge g487))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles028388366 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 5 7 1) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

noncomputable def record028388366 (body : ∀ p,Universal (edge ((PortOrder.forests g37 g291 g488 g37) p)) ((PortOrder.four 1 8 9 1) p)) : PortOrder.Rule (edge g487) :=
  PortOrder.labelled g487 (PortOrder.four 1 5 7 1) (PortOrder.four 1 8 9 1) (PortOrder.four 13 8 14 14) (PortOrder.forests g37 g291 g488 g37) body roles028388366 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g487.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g291 g488 g37) p)) (roles028388366 e.1) (roles028388366 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry028388366 : PortOrder.Entry where
  id := "c16-028388366"
  tree := g487
  left := 1
  right := 0
  size := (PortOrder.four 1 5 7 1)
  budget := (PortOrder.four 1 8 9 1)
  pieces := (PortOrder.forests g37 g291 g488 g37)
  marked := fun body => PortOrder.on_balanced_arc (record028388366 body) 1 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 13 8 14 14) p ≤ 14; decide)
  universal := by exact @case028388366

def g503 : Edges 16 := [(0,14), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1), (8,0), (8,9), (9,10), (11,9), (12,9), (13,9), (15,0)]

def g504 : Edges 7 := [(0,1), (1,2), (3,1), (4,1), (5,1)]

def g505 : Edges 6 := [(0,1), (1,2), (3,1), (4,1), (5,1)]

def g505p1 : Rule (edge g505) :=
  labelled_rule g505 g2 g37 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3]).get
    4 1 (by exact @boundg2) (by exact @boundg37) (by decide) (by decide)

theorem boundg505 : Universal (edge g505) 9 :=
  by_window ([g505p1] : List (Rule (edge g505))).get 9 4 1 (by decide) (by decide)

theorem boundg504 : Universal (edge g504) 9 :=
  combine_pieces g504 g505 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    9 1 (by exact @boundg505) (by exact @boundg37) (by decide) (by decide)

noncomputable def a17roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 5 7 1) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

noncomputable def a17 : PortOrder.Rule (edge g503) :=
  PortOrder.labelled g503 (PortOrder.four 1 5 7 1) (PortOrder.four 1 8 9 1) (PortOrder.four 13 8 14 14)
    (PortOrder.forests g37 g291 g504 g37) (PortOrder.four_bounds g37 g291 g504 g37 (by exact @boundg37) (by exact @boundg291) (by exact @boundg504) (by exact @boundg37))
    a17roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g503.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g291 g504 g37) p)) (a17roles e.1) (a17roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked028388367 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 1=x ∧ f 0=y ∧ ∀ u v,edge g503 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a17 1 0 rfl rfl (by decide) R ht x y xy dx dy

def g506 : Edges 14 := [(0,1), (2,1), (3,1), (4,1), (5,1), (6,0), (7,8), (8,9), (10,8), (11,8), (12,8)]

def g507 : Edges 7 := [(0,1), (2,1), (3,1), (4,1), (5,1), (6,0)]

def g508 : Edges 6 := [(5,0)]

theorem boundg508 : Universal (edge g508) 6 :=
  combine_pieces g508 g7 g2 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1]).get
    2 4 (by exact @boundg7) (by exact @boundg2) (by decide) (by decide)

def g507p1 : Rule (edge g507) :=
  labelled_rule g507 g508 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg508) (by exact @boundg1) (by decide) (by decide)

theorem boundg507 : Universal (edge g507) 12 :=
  by_window ([g507p1] : List (Rule (edge g507))).get 12 6 0 (by decide) (by decide)

theorem boundg506 : Universal (edge g506) 16 :=
  combine_pieces g506 g507 g504 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 9 (by exact @boundg507) (by exact @boundg504) (by decide) (by decide)

def g503p0 : Rule (edge g503) :=
  labelled_rule g503 g506 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 0), .inl 13]).get
    16 1 (by exact @boundg506) (by exact @boundg37) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch
