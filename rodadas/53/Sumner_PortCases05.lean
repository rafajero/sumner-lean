import Sumner_PortCases04

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def middle45grade : Fin 15 → ℕ := ([0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle45 : PortOrder.Middle (edge g262) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g262) middle45grade 24 10 13 {2}
    [(1,2,true,0), (4,2,false,0), (5,2,false,0), (0,1,false,0), (6,1,true,0), (7,0,true,0), (14,0,false,0), (8,7,false,0), (10,8,false,0), (11,8,false,0), (12,8,false,0), (13,7,true,0), (9,8,true,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g262) (edge g37) middle45grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g263 : Edges 13 := [(0,5), (1,0), (1,2), (3,1), (4,1), (6,12), (7,6), (7,8), (9,7), (10,7), (11,7)]

theorem boundg263 : Universal (edge g263) 14 :=
  combine_pieces g263 g114 g116 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 7 (by exact @boundg114) (by exact @boundg116) (by decide) (by decide)

def g262p0 : Rule (edge g262) :=
  labelled_rule g262 g37 g263 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0]).get
    1 14 (by exact @boundg37) (by exact @boundg263) (by decide) (by decide)

def g264 : Edges 13 := [(0,5), (1,2), (3,1), (4,1), (5,11), (6,5), (6,7), (8,6), (9,6), (10,6), (12,0)]

theorem boundg264 : Universal (edge g264) 14 :=
  combine_pieces g264 g135 g241 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 5 (by exact @boundg135) (by exact @boundg241) (by decide) (by decide)

def g262p1 : Rule (edge g262) :=
  labelled_rule g262 g264 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 1 (by exact @boundg264) (by exact @boundg37) (by decide) (by decide)

def g265 : Edges 14 := [(0,1), (0,6), (1,5), (2,1), (3,2), (4,2), (6,12), (7,6), (7,8), (9,7), (10,7), (11,7), (13,0)]

noncomputable def middle46grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0]).get

theorem middle46 : PortOrder.Middle (edge g265) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g265) middle46grade 22 9 11 {7}
    [(6,7,true,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (0,6,false,0), (12,6,true,0), (1,0,true,0), (5,1,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (13,0,false,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g265) (edge g37) middle46grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g266 : Edges 12 := [(0,4), (1,0), (2,1), (3,1), (5,11), (6,5), (6,7), (8,6), (9,6), (10,6)]

theorem boundg266 : Universal (edge g266) 13 :=
  combine_pieces g266 g114 g245 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 6 (by exact @boundg114) (by exact @boundg245) (by decide) (by decide)

def g265p0 : Rule (edge g265) :=
  labelled_rule g265 g37 g266 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0]).get
    1 13 (by exact @boundg37) (by exact @boundg266) (by decide) (by decide)

def g267 : Edges 12 := [(0,4), (2,1), (3,1), (4,10), (5,4), (5,6), (7,5), (8,5), (9,5), (11,0)]

theorem boundg267 : Universal (edge g267) 13 :=
  combine_pieces g267 g135 g14 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg135) (by exact @boundg14) (by decide) (by decide)

def g265p1 : Rule (edge g265) :=
  labelled_rule g265 g267 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg267) (by exact @boundg37) (by decide) (by decide)

def g265p3 : Rule (edge g265) :=
  labelled_rule g265 g1 g221 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg1) (by exact @boundg221) (by decide) (by decide)

def g268 : Edges 13 := [(0,1), (0,5), (2,1), (3,2), (4,2), (5,11), (6,5), (6,7), (8,6), (9,6), (10,6), (12,0)]

noncomputable def middle47grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0]).get

theorem middle47 : PortOrder.Middle (edge g268) 19 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g268) middle47grade 19 7 9 {6}
    [(5,6,true,0), (8,6,false,0), (9,6,false,0), (10,6,false,0), (0,5,false,0), (11,5,true,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (12,0,false,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g268) (edge g37) middle47grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g269 : Edges 11 := [(1,0), (2,1), (3,1), (4,10), (5,4), (5,6), (7,5), (8,5), (9,5)]

theorem boundg269 : Universal (edge g269) 12 :=
  combine_pieces g269 g114 g252 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 5 (by exact @boundg114) (by exact @boundg252) (by decide) (by decide)

def g268p0 : Rule (edge g268) :=
  labelled_rule g268 g37 g269 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 12 (by exact @boundg37) (by exact @boundg269) (by decide) (by decide)

def g268p1 : Rule (edge g268) :=
  labelled_rule g268 g267 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg267) (by exact @boundg1) (by decide) (by decide)

def g270 : Edges 9 := [(0,1), (0,5), (2,1), (3,2), (4,2), (5,7), (8,0)]

theorem boundg270 : Universal (edge g270) 10 :=
  combine_pieces g270 g250 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inl 6, .inl 7]).get
    10 1 (by exact @boundg250) (by exact @boundg37) (by decide) (by decide)

def g268p6 : Rule (edge g268) :=
  labelled_rule g268 g25 g270 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8)]).get
    3 10 (by exact @boundg25) (by exact @boundg270) (by decide) (by decide)

def g268p3 : Rule (edge g268) :=
  labelled_rule g268 g1 g224 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg1) (by exact @boundg224) (by decide) (by decide)

def g271 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,6), (7,5), (8,5), (9,5), (10,0)]

theorem boundg271 : Universal (edge g271) 12 :=
  combine_pieces g271 g118 g254 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5]).get
    7 7 (by exact @boundg118) (by exact @boundg254) (by decide) (by decide)

def g268p5 : Rule (edge g268) :=
  labelled_rule g268 g271 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10]).get
    12 1 (by exact @boundg271) (by exact @boundg37) (by decide) (by decide)

theorem boundg268 : Universal (edge g268) 19 :=
  ScoreSeed.by_scores ([g268p0, g268p1, g268p6, g268p3, g268p5] : List (Rule (edge g268))).get 19 7 9 (by decide) middle47

def g265p5 : Rule (edge g265) :=
  labelled_rule g265 g268 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg268) (by exact @boundg1) (by decide) (by decide)

def g272 : Edges 10 := [(0,1), (0,6), (1,5), (2,1), (3,2), (4,2), (6,8), (9,0)]

theorem boundg272 : Universal (edge g272) 12 :=
  combine_pieces g272 g256 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7, .inl 8]).get
    12 1 (by exact @boundg256) (by exact @boundg37) (by decide) (by decide)

def g265p7 : Rule (edge g265) :=
  labelled_rule g265 g25 g272 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9)]).get
    3 12 (by exact @boundg25) (by exact @boundg272) (by decide) (by decide)

theorem boundg265 : Universal (edge g265) 22 :=
  ScoreSeed.by_scores ([g265p0, g265p1, g265p3, g265p5, g265p7] : List (Rule (edge g265))).get 22 9 11 (by decide) middle46

def g262p3 : Rule (edge g262) :=
  labelled_rule g262 g265 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg265) (by exact @boundg1) (by decide) (by decide)

def g262p4 : Rule (edge g262) :=
  labelled_rule g262 g1 g218 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg1) (by exact @boundg218) (by decide) (by decide)

theorem boundg262 : Universal (edge g262) 24 :=
  ScoreSeed.by_scores ([g262p0, g262p1, g262p3, g262p4] : List (Rule (edge g262))).get 24 10 13 (by decide) middle45

def g259p3 : Rule (edge g259) :=
  labelled_rule g259 g262 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg262) (by exact @boundg1) (by decide) (by decide)

def g259p5 : Rule (edge g259) :=
  labelled_rule g259 g1 g216 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg1) (by exact @boundg216) (by decide) (by decide)

theorem case028385229 : Universal (edge g259) 30 :=
  PortOrder.balanced ([g259p0, g259p1, g259p3, g259p5] : List (Rule (edge g259))).get a10 (by decide) (by decide)

noncomputable def roles028385229 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 7 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def record028385229 (body : ∀ p,Universal (edge ((PortOrder.forests g37 g93 g118 g37) p)) ((PortOrder.four 1 9 7 1) p)) : PortOrder.Rule (edge g259) :=
  PortOrder.labelled g259 (PortOrder.four 1 7 5 1) (PortOrder.four 1 9 7 1) (PortOrder.four 13 9 14 14) (PortOrder.forests g37 g93 g118 g37) body roles028385229 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g259.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g93 g118 g37) p)) (roles028385229 e.1) (roles028385229 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry028385229 : PortOrder.Entry where
  id := "c16-028385229"
  tree := g259
  left := 0
  right := 8
  size := (PortOrder.four 1 7 5 1)
  budget := (PortOrder.four 1 9 7 1)
  pieces := (PortOrder.forests g37 g93 g118 g37)
  marked := fun body => PortOrder.on_balanced_arc (record028385229 body) 0 8 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 13 9 14 14) p ≤ 14; decide)
  universal := by exact @case028385229

def g273 : Edges 16 := [(0,1), (0,8), (1,7), (2,1), (2,3), (4,2), (5,2), (6,2), (8,14), (9,8), (9,10), (11,9), (12,9), (13,9), (15,0)]

noncomputable def a11roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 7 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g273) :=
  PortOrder.labelled g273 (PortOrder.four 1 7 5 1) (PortOrder.four 1 9 7 1) (PortOrder.four 13 9 14 14)
    (PortOrder.forests g37 g114 g118 g37) (PortOrder.four_bounds g37 g114 g118 g37 (by exact @boundg37) (by exact @boundg114) (by exact @boundg118) (by exact @boundg37))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g273.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g114 g118 g37) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked028385236 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 8=y ∧ ∀ u v,edge g273 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a11 0 8 rfl rfl (by decide) R ht x y xy dx dy

def g274 : Edges 14 := [(0,6), (1,0), (1,2), (3,1), (4,1), (5,1), (7,13), (8,7), (8,9), (10,8), (11,8), (12,8)]

theorem boundg274 : Universal (edge g274) 16 :=
  combine_pieces g274 g114 g114 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    9 9 (by exact @boundg114) (by exact @boundg114) (by decide) (by decide)

def g273p0 : Rule (edge g273) :=
  labelled_rule g273 g37 g274 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
    1 16 (by exact @boundg37) (by exact @boundg274) (by decide) (by decide)

def g275 : Edges 14 := [(0,6), (1,2), (3,1), (4,1), (5,1), (6,12), (7,6), (7,8), (9,7), (10,7), (11,7), (13,0)]

theorem boundg275 : Universal (edge g275) 16 :=
  combine_pieces g275 g135 g118 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 7 (by exact @boundg135) (by exact @boundg118) (by decide) (by decide)

def g273p1 : Rule (edge g273) :=
  labelled_rule g273 g275 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg275) (by exact @boundg37) (by decide) (by decide)

def g276 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (3,2), (4,2), (5,2), (7,13), (8,7), (8,9), (10,8), (11,8), (12,8), (14,0)]

def g277 : Edges 15 := [(0,14), (1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (8,10), (8,11), (8,12), (9,8), (13,7)]

noncomputable def middle48grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0]).get

theorem middle48 : PortOrder.Middle (edge g277) 24 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g277) middle48grade 24 10 14 {8}
    [(7,8,false,0), (10,8,true,0), (9,8,false,0), (0,7,true,0), (13,7,false,0), (1,0,false,0), (2,1,true,0), (6,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (14,0,true,0), (11,8,true,0), (12,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g277) (edge g37) middle48grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g278 : Edges 13 := [(0,5), (1,0), (2,1), (3,1), (4,1), (6,12), (7,6), (7,8), (9,7), (10,7), (11,7)]

theorem boundg278 : Universal (edge g278) 15 :=
  combine_pieces g278 g119 g114 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 9 (by exact @boundg119) (by exact @boundg114) (by decide) (by decide)

def g276p0 : Rule (edge g276) :=
  labelled_rule g276 g37 g278 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0]).get
    1 15 (by exact @boundg37) (by exact @boundg278) (by decide) (by decide)

def g279 : Edges 13 := [(0,5), (2,1), (3,1), (4,1), (5,11), (6,5), (6,7), (8,6), (9,6), (10,6), (12,0)]

theorem boundg279 : Universal (edge g279) 15 :=
  combine_pieces g279 g135 g120 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @boundg135) (by exact @boundg120) (by decide) (by decide)

def g276p1 : Rule (edge g276) :=
  labelled_rule g276 g279 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg279) (by exact @boundg37) (by decide) (by decide)

def g276p2 : Rule (edge g276) :=
  labelled_rule g276 g25 g122 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 14 (by exact @boundg25) (by exact @boundg122) (by decide) (by decide)

def g276p3 : Rule (edge g276) :=
  labelled_rule g276 g1 g265 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg1) (by exact @boundg265) (by decide) (by decide)

def g280 : Edges 14 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (6,12), (7,6), (7,8), (9,7), (10,7), (11,7), (13,0)]

noncomputable def middle49grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0]).get

theorem middle49 : PortOrder.Middle (edge g280) 21 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g280) middle49grade 21 7 10 {7}
    [(6,7,true,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (0,6,false,0), (12,6,true,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (13,0,false,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g280) (edge g37) middle49grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g281 : Edges 10 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (6,8), (9,0)]

def g282 : Edges 9 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (6,7), (8,0)]

def g283 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,6)]

def g284 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

def g284p1 : Rule (edge g284) :=
  labelled_rule g284 g25 g37 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 1 (by exact @boundg25) (by exact @boundg37) (by decide) (by decide)

theorem boundg284 : Universal (edge g284) 7 :=
  by_window ([g284p1] : List (Rule (edge g284))).get 7 3 1 (by decide) (by decide)

theorem boundg283 : Universal (edge g283) 7 :=
  combine_pieces g283 g284 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    7 2 (by exact @boundg284) (by exact @boundg44) (by decide) (by decide)

def g282p0 : Rule (edge g282) :=
  labelled_rule g282 g37 g283 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg37) (by exact @boundg283) (by decide) (by decide)

def g282p2 : Rule (edge g282) :=
  labelled_rule g282 g25 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg25) (by exact @boundg45) (by decide) (by decide)

theorem boundg282 : Universal (edge g282) 11 :=
  by_window ([g282p0, g282p2] : List (Rule (edge g282))).get 11 1 5 (by decide) (by decide)

theorem boundg281 : Universal (edge g281) 11 :=
  combine_pieces g281 g282 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7, .inl 8]).get
    11 1 (by exact @boundg282) (by exact @boundg37) (by decide) (by decide)

def g280p7 : Rule (edge g280) :=
  labelled_rule g280 g25 g281 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9)]).get
    3 11 (by exact @boundg25) (by exact @boundg281) (by decide) (by decide)

def g280p1 : Rule (edge g280) :=
  labelled_rule g280 g279 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg279) (by exact @boundg1) (by decide) (by decide)

def g285 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,11), (6,5), (6,7), (8,6), (9,6), (10,6)]

theorem boundg285 : Universal (edge g285) 14 :=
  combine_pieces g285 g284 g114 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    7 9 (by exact @boundg284) (by exact @boundg114) (by decide) (by decide)

def g280p0 : Rule (edge g280) :=
  labelled_rule g280 g37 g285 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0]).get
    1 14 (by exact @boundg37) (by exact @boundg285) (by decide) (by decide)

def g280p3 : Rule (edge g280) :=
  labelled_rule g280 g1 g268 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg1) (by exact @boundg268) (by decide) (by decide)

def g286 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,7), (8,6), (9,6), (10,6), (11,0)]

def g287 : Edges 7 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0)]

def g288 : Edges 6 := [(2,1), (3,1), (4,1), (5,0)]

theorem boundg288 : Universal (edge g288) 6 :=
  combine_pieces g288 g120 g7 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1]).get
    6 2 (by exact @boundg120) (by exact @boundg7) (by decide) (by decide)

def g287p1 : Rule (edge g287) :=
  labelled_rule g287 g288 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg288) (by exact @boundg1) (by decide) (by decide)

def g287p2 : Rule (edge g287) :=
  labelled_rule g287 g25 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2)]).get
    3 3 (by exact @boundg25) (by exact @boundg49) (by decide) (by decide)

theorem boundg287 : Universal (edge g287) 9 :=
  by_window ([g287p1, g287p2] : List (Rule (edge g287))).get 9 3 0 (by decide) (by decide)

theorem boundg286 : Universal (edge g286) 14 :=
  combine_pieces g286 g287 g118 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6]).get
    9 7 (by exact @boundg287) (by exact @boundg118) (by decide) (by decide)

def g280p6 : Rule (edge g280) :=
  labelled_rule g280 g286 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inl 11]).get
    14 1 (by exact @boundg286) (by exact @boundg37) (by decide) (by decide)

theorem boundg280 : Universal (edge g280) 21 :=
  ScoreSeed.by_scores ([g280p7, g280p1, g280p0, g280p3, g280p6] : List (Rule (edge g280))).get 21 7 10 (by decide) middle49

def g276p6 : Rule (edge g276) :=
  labelled_rule g276 g280 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg280) (by exact @boundg1) (by decide) (by decide)

theorem boundg276 : Universal (edge g276) 24 :=
  ScoreSeed.by_scores ([g276p0, g276p1, g276p2, g276p3, g276p6] : List (Rule (edge g276))).get 24 9 13 (by decide) (PortOrder.turn_middle (D:=edge g276) (E:=edge g277) (by decide) middle48 (by decide))

def g273p3 : Rule (edge g273) :=
  labelled_rule g273 g276 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg276) (by exact @boundg1) (by decide) (by decide)

def g273p4 : Rule (edge g273) :=
  labelled_rule g273 g1 g262 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg1) (by exact @boundg262) (by decide) (by decide)

theorem case028385236 : Universal (edge g273) 30 :=
  PortOrder.balanced ([g273p0, g273p1, g273p3, g273p4] : List (Rule (edge g273))).get a11 (by decide) (by decide)

noncomputable def roles028385236 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 7 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def record028385236 (body : ∀ p,Universal (edge ((PortOrder.forests g37 g114 g118 g37) p)) ((PortOrder.four 1 9 7 1) p)) : PortOrder.Rule (edge g273) :=
  PortOrder.labelled g273 (PortOrder.four 1 7 5 1) (PortOrder.four 1 9 7 1) (PortOrder.four 13 9 14 14) (PortOrder.forests g37 g114 g118 g37) body roles028385236 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g273.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g114 g118 g37) p)) (roles028385236 e.1) (roles028385236 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry028385236 : PortOrder.Entry where
  id := "c16-028385236"
  tree := g273
  left := 0
  right := 8
  size := (PortOrder.four 1 7 5 1)
  budget := (PortOrder.four 1 9 7 1)
  pieces := (PortOrder.forests g37 g114 g118 g37)
  marked := fun body => PortOrder.on_balanced_arc (record028385236 body) 0 8 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 13 9 14 14) p ≤ 14; decide)
  universal := by exact @case028385236

def g289 : Edges 16 := [(0,1), (0,8), (1,7), (2,1), (3,2), (4,2), (5,2), (6,2), (9,8), (9,10), (9,11), (9,12), (13,9), (14,0), (15,0)]

def g290 : Edges 6 := [(1,0), (1,2), (1,3), (1,4), (5,1)]

def g291 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g290p1 : Rule (edge g290) :=
  labelled_rule g290 g37 g2 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg37) (by exact @boundg2) (by decide) (by decide)

theorem boundg290 : Universal (edge g290) 9 :=
  by_window ([g290p1] : List (Rule (edge g290))).get 9 1 4 (by decide) (by decide)

def g291p0 : Rule (edge g291) :=
  labelled_rule g291 g2 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 0 (by exact @boundg2) (by exact @boundg1) (by decide) (by decide)

theorem boundg291 : Universal (edge g291) 8 :=
  by_window ([g291p0] : List (Rule (edge g291))).get 8 4 0 (by decide) (by decide)

noncomputable def a12roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 6 5 1) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,true),(0 : Fin 6)⟩, .inr ⟨(false,true),(1 : Fin 6)⟩, .inr ⟨(false,true),(2 : Fin 6)⟩, .inr ⟨(false,true),(3 : Fin 6)⟩, .inr ⟨(false,true),(4 : Fin 6)⟩, .inr ⟨(false,true),(5 : Fin 6)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g289) :=
  PortOrder.labelled g289 (PortOrder.four 2 6 5 1) (PortOrder.four 2 9 8 1) (PortOrder.four 13 9 14 14)
    (PortOrder.forests g9 g290 g291 g37) (PortOrder.four_bounds g9 g290 g291 g37 (by exact @boundg9) (by exact @boundg290) (by exact @boundg291) (by exact @boundg37))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g289.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g290 g291 g37) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked028387620 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 1=y ∧ ∀ u v,edge g289 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a12 0 1 rfl rfl (by decide) R ht x y xy dx dy

def g292 : Edges 14 := [(0,1), (0,8), (1,7), (2,1), (3,2), (4,2), (5,2), (6,2), (12,0), (13,0)]

def g293 : Edges 11 := [(0,1), (0,8), (1,7), (2,1), (3,2), (4,2), (5,2), (6,2), (9,0), (10,0)]

def g294 : Edges 6 := [(0,1), (0,3), (1,2), (4,0), (5,0)]

def g295 : Edges 3 := [(0,1)]

theorem boundg295 : Universal (edge g295) 3 :=
  combine_pieces g295 g44 g37 ([.inl 0, .inl 1, .inr 0]).get
    2 1 (by exact @boundg44) (by exact @boundg37) (by decide) (by decide)

def g294p0 : Rule (edge g294) :=
  labelled_rule g294 g9 g295 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg9) (by exact @boundg295) (by decide) (by decide)

def g296 : Edges 5 := [(0,1), (0,3), (1,2), (4,0)]

theorem boundg296 : Universal (edge g296) 5 :=
  PortSmall.certified g296 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 3, 4, 0]).get, ([1, 3, 4, 2, 0]).get, ([2, 3, 4, 0, 1]).get, ([0, 2, 3, 1, 4]).get, ([0, 1, 2, 4, 3]).get, ([3, 1, 2, 4, 0]).get] (by decide) (by decide) (by decide)

def g294p4 : Rule (edge g294) :=
  labelled_rule g294 g1 g296 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg296) (by decide) (by decide)

theorem boundg294 : Universal (edge g294) 7 :=
  by_window ([g294p0, g294p4] : List (Rule (edge g294))).get 7 0 3 (by decide) (by decide)

def g293p2 : Rule (edge g293) :=
  labelled_rule g293 g2 g294 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg2) (by exact @boundg294) (by decide) (by decide)

def g297 : Edges 8 := [(0,6), (1,0), (2,1), (3,1), (4,1), (5,1)]

def g298 : Edges 7 := [(0,6), (1,0), (2,1), (3,1), (4,1), (5,1)]

def g298p1 : Rule (edge g298) :=
  labelled_rule g298 g2 g44 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1)]).get
    4 2 (by exact @boundg2) (by exact @boundg44) (by decide) (by decide)

def g298p0 : Rule (edge g298) :=
  labelled_rule g298 g291 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0)]).get
    8 1 (by exact @boundg291) (by exact @boundg37) (by decide) (by decide)

theorem boundg298 : Universal (edge g298) 10 :=
  by_window ([g298p1, g298p0] : List (Rule (edge g298))).get 10 4 1 (by decide) (by decide)

theorem boundg297 : Universal (edge g297) 10 :=
  combine_pieces g297 g298 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    10 1 (by exact @boundg298) (by exact @boundg37) (by decide) (by decide)

def g293p0 : Rule (edge g293) :=
  labelled_rule g293 g9 g297 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 10 (by exact @boundg9) (by exact @boundg297) (by decide) (by decide)

def g299 : Edges 10 := [(0,1), (0,8), (1,7), (2,1), (3,2), (4,2), (5,2), (6,2), (9,0)]

def g300 : Edges 8 := [(0,6), (2,1), (3,1), (4,1), (5,1), (7,0)]

theorem boundg300 : Universal (edge g300) 8 :=
  combine_pieces g300 g291 g49 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2]).get
    8 3 (by exact @boundg291) (by exact @boundg49) (by decide) (by decide)

def g299p1 : Rule (edge g299) :=
  labelled_rule g299 g300 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7]).get
    8 1 (by exact @boundg300) (by exact @boundg37) (by decide) (by decide)

def g299p2 : Rule (edge g299) :=
  labelled_rule g299 g2 g296 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @boundg2) (by exact @boundg296) (by decide) (by decide)

theorem boundg299 : Universal (edge g299) 13 :=
  by_window ([g299p1, g299p2] : List (Rule (edge g299))).get 13 4 1 (by decide) (by decide)

def g293p9 : Rule (edge g293) :=
  labelled_rule g293 g1 g299 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 13 (by exact @boundg1) (by exact @boundg299) (by decide) (by decide)

theorem boundg293 : Universal (edge g293) 15 :=
  by_window ([g293p2, g293p0, g293p9] : List (Rule (edge g293))).get 15 0 7 (by decide) (by decide)

theorem boundg292 : Universal (edge g292) 15 :=
  combine_pieces g292 g293 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inl 9, .inl 10]).get
    15 3 (by exact @boundg293) (by exact @boundg25) (by decide) (by decide)

def g289p9 : Rule (edge g289) :=
  labelled_rule g289 g37 g292 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12), .inr (.inl 13)]).get
    1 15 (by exact @boundg37) (by exact @boundg292) (by decide) (by decide)

def g301 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (3,2), (4,2), (5,2), (8,7), (8,9), (8,10), (8,11), (12,8), (13,0), (14,0)]

noncomputable def middle50grade : Fin 15 → ℕ := ([0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle50 : PortOrder.Middle (edge g301) 24 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g301) middle50grade 24 9 13 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (13,0,false,0), (3,2,false,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (4,2,false,0), (5,2,false,0), (14,0,false,0), (6,1,true,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g301) (edge g37) middle50grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g302 : Edges 13 := [(0,1), (0,7), (1,6), (2,1), (3,2), (4,2), (5,2), (11,0), (12,0)]

def g303 : Edges 10 := [(0,1), (0,7), (1,6), (2,1), (3,2), (4,2), (5,2), (8,0), (9,0)]

def g304 : Edges 7 := [(0,5), (1,0), (2,1), (3,1), (4,1)]

theorem boundg304 : Universal (edge g304) 8 :=
  combine_pieces g304 g119 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    8 1 (by exact @boundg119) (by exact @boundg37) (by decide) (by decide)

def g303p0 : Rule (edge g303) :=
  labelled_rule g303 g9 g304 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 8 (by exact @boundg9) (by exact @boundg304) (by decide) (by decide)

def g305 : Edges 9 := [(0,1), (0,6), (1,5), (2,1), (3,2), (4,2), (7,0), (8,0)]

def g306 : Edges 6 := [(0,4), (1,0), (2,1), (3,1)]

theorem boundg306 : Universal (edge g306) 6 :=
  combine_pieces g306 g245 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    6 1 (by exact @boundg245) (by exact @boundg37) (by decide) (by decide)

def g305p0 : Rule (edge g305) :=
  labelled_rule g305 g9 g306 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg9) (by exact @boundg306) (by decide) (by decide)

def g307 : Edges 8 := [(0,1), (0,5), (1,4), (2,1), (3,2), (6,0), (7,0)]

def g308 : Edges 5 := [(0,3), (1,0), (2,1)]

theorem boundg308 : Universal (edge g308) 5 :=
  combine_pieces g308 g62 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    4 1 (by exact @boundg62) (by exact @boundg37) (by decide) (by decide)

def g307p0 : Rule (edge g307) :=
  labelled_rule g307 g9 g308 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg9) (by exact @boundg308) (by decide) (by decide)

def g309 : Edges 7 := [(0,1), (0,5), (1,4), (2,1), (3,2), (6,0)]

noncomputable def middle51grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle51 : PortOrder.Middle (edge g309) 8 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g309) middle51grade 8 3 4 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (3,2,false,0), (6,0,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g309) (edge g37) middle51grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g309p0 : Rule (edge g309) :=
  labelled_rule g309 g37 g308 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg37) (by exact @boundg308) (by decide) (by decide)

def g310 : Edges 5 := [(0,3), (2,1), (4,0)]

theorem boundg310 : Universal (edge g310) 5 :=
  combine_pieces g310 g49 g7 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2]).get
    3 2 (by exact @boundg49) (by exact @boundg7) (by decide) (by decide)

def g309p1 : Rule (edge g309) :=
  labelled_rule g309 g310 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4]).get
    5 1 (by exact @boundg310) (by exact @boundg37) (by decide) (by decide)

def g311 : Edges 6 := [(0,1), (0,4), (1,3), (2,1), (5,0)]

noncomputable def middle52grade : Fin 6 → ℕ := ([3, 0, 0, 0, 0, 0]).get

theorem middle52 : PortOrder.Middle (edge g311) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g311) middle52grade 7 3 3 {0}
    [(1,0,true,0), (4,0,true,0), (3,1,true,0), (2,1,false,0), (5,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g311) (edge g37) middle52grade {0} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g312 : Edges 4 := [(0,2), (1,0)]

theorem boundg312 : Universal (edge g312) 4 :=
  combine_pieces g312 g68 g37 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    3 1 (by exact @boundg68) (by exact @boundg37) (by decide) (by decide)

def g311p0 : Rule (edge g311) :=
  labelled_rule g311 g37 g312 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg37) (by exact @boundg312) (by decide) (by decide)

def g313 : Edges 4 := [(0,2), (3,0)]

theorem boundg313 : Universal (edge g313) 4 :=
  combine_pieces g313 g49 g37 ([.inl 0, .inr 0, .inl 1, .inl 2]).get
    3 1 (by exact @boundg49) (by exact @boundg37) (by decide) (by decide)

def g311p1 : Rule (edge g311) :=
  labelled_rule g311 g313 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3]).get
    4 1 (by exact @boundg313) (by exact @boundg37) (by decide) (by decide)

def g311p2 : Rule (edge g311) :=
  labelled_rule g311 g1 g296 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg296) (by decide) (by decide)

def g314 : Edges 5 := [(0,1), (0,3), (2,1), (4,0)]

theorem boundg314 : Universal (edge g314) 5 :=
  PortSmall.certified g314 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 4, 3, 2, 0]).get, ([3, 1, 0, 4, 2]).get, ([1, 2, 0, 3, 4]).get, ([0, 1, 4, 3, 2]).get, ([3, 0, 2, 4, 1]).get] (by decide) (by decide) (by decide)

def g311p3 : Rule (edge g311) :=
  labelled_rule g311 g314 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    5 0 (by exact @boundg314) (by exact @boundg1) (by decide) (by decide)

theorem boundg311 : Universal (edge g311) 7 :=
  ScoreSeed.by_scores ([g311p0, g311p1, g311p2, g311p3] : List (Rule (edge g311))).get 7 3 3 (by decide) middle52

def g309p3 : Rule (edge g309) :=
  labelled_rule g309 g1 g311 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg1) (by exact @boundg311) (by decide) (by decide)

def g315 : Edges 6 := [(0,1), (0,4), (2,1), (3,2), (5,0)]

noncomputable def middle53grade : Fin 6 → ℕ := ([3, 0, 0, 0, 0, 0]).get

theorem middle53 : PortOrder.Middle (edge g315) 7 2 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g315) middle53grade 7 2 3 {0}
    [(1,0,true,0), (4,0,true,0), (2,1,false,0), (3,2,false,0), (5,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g315) (edge g37) middle53grade {0} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g316 : Edges 4 := [(1,0), (2,1)]

theorem boundg316 : Universal (edge g316) 4 :=
  combine_pieces g316 g193 g37 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    3 1 (by exact @boundg193) (by exact @boundg37) (by decide) (by decide)

def g315p0 : Rule (edge g315) :=
  labelled_rule g315 g37 g316 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg37) (by exact @boundg316) (by decide) (by decide)

def g315p1 : Rule (edge g315) :=
  labelled_rule g315 g310 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg310) (by exact @boundg1) (by decide) (by decide)

def g315p3 : Rule (edge g315) :=
  labelled_rule g315 g1 g314 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg314) (by decide) (by decide)

theorem boundg315 : Universal (edge g315) 7 :=
  ScoreSeed.by_scores ([g315p0, g315p1, g315p3] : List (Rule (edge g315))).get 7 2 3 (by decide) middle53

def g309p4 : Rule (edge g309) :=
  labelled_rule g309 g315 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    7 0 (by exact @boundg315) (by exact @boundg1) (by decide) (by decide)

theorem boundg309 : Universal (edge g309) 8 :=
  ScoreSeed.by_scores ([g309p0, g309p1, g309p3, g309p4] : List (Rule (edge g309))).get 8 3 4 (by decide) middle51

def g307p6 : Rule (edge g307) :=
  labelled_rule g307 g1 g309 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg309) (by decide) (by decide)

theorem boundg307 : Universal (edge g307) 10 :=
  by_window ([g307p0, g307p6] : List (Rule (edge g307))).get 10 0 5 (by decide) (by decide)

def g305p3 : Rule (edge g305) :=
  labelled_rule g305 g1 g307 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg307) (by decide) (by decide)

theorem boundg305 : Universal (edge g305) 12 :=
  by_window ([g305p0, g305p3] : List (Rule (edge g305))).get 12 0 6 (by decide) (by decide)

def g303p3 : Rule (edge g303) :=
  labelled_rule g303 g1 g305 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg1) (by exact @boundg305) (by decide) (by decide)

def g303p2 : Rule (edge g303) :=
  labelled_rule g303 g25 g294 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 7 (by exact @boundg25) (by exact @boundg294) (by decide) (by decide)

theorem boundg303 : Universal (edge g303) 14 :=
  by_window ([g303p0, g303p3, g303p2] : List (Rule (edge g303))).get 14 0 7 (by decide) (by decide)

theorem boundg302 : Universal (edge g302) 14 :=
  combine_pieces g302 g303 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9]).get
    14 3 (by exact @boundg303) (by exact @boundg25) (by decide) (by decide)

def g301p8 : Rule (edge g301) :=
  labelled_rule g301 g37 g302 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg37) (by exact @boundg302) (by decide) (by decide)

def g317 : Edges 13 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,6), (11,0), (12,0)]

def g318 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,2), (7,0), (8,0)]

noncomputable def middle54grade : Fin 9 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle54 : PortOrder.Middle (edge g318) 13 4 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g318) middle54grade 13 4 6 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (7,0,false,0), (8,0,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g318) (edge g37) middle54grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g319 : Edges 7 := [(0,1), (5,0), (6,0)]

theorem boundg319 : Universal (edge g319) 7 :=
  combine_pieces g319 g241 g25 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3]).get
    5 3 (by exact @boundg241) (by exact @boundg25) (by decide) (by decide)

def g318p2 : Rule (edge g318) :=
  labelled_rule g318 g37 g319 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg37) (by exact @boundg319) (by decide) (by decide)

def g320 : Edges 8 := [(1,2), (1,3), (1,4), (5,1), (6,0), (7,0)]

theorem boundg320 : Universal (edge g320) 9 :=
  combine_pieces g320 g39 g14 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2]).get
    7 4 (by exact @boundg39) (by exact @boundg14) (by decide) (by decide)

def g318p1 : Rule (edge g318) :=
  labelled_rule g318 g320 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @boundg320) (by exact @boundg1) (by decide) (by decide)

def g321 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,2), (7,0)]

noncomputable def middle55grade : Fin 8 → ℕ := ([0, 0, 5, 0, 0, 0, 0, 0]).get

theorem middle55 : PortOrder.Middle (edge g321) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g321) middle55grade 11 4 5 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (7,0,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g321) (edge g37) middle55grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g321p1 : Rule (edge g321) :=
  labelled_rule g321 g52 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg52) (by exact @boundg1) (by decide) (by decide)

def g322 : Edges 6 := [(0,1), (5,0)]

theorem boundg322 : Universal (edge g322) 6 :=
  combine_pieces g322 g49 g25 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2]).get
    3 3 (by exact @boundg49) (by exact @boundg25) (by decide) (by decide)

def g321p2 : Rule (edge g321) :=
  labelled_rule g321 g37 g322 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg37) (by exact @boundg322) (by decide) (by decide)

def g323 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,2)]

def g324 : Edges 5 := [(0,1)]

theorem boundg324 : Universal (edge g324) 5 :=
  combine_pieces g324 g44 g25 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2]).get
    2 3 (by exact @boundg44) (by exact @boundg25) (by decide) (by decide)

def g323p2 : Rule (edge g323) :=
  labelled_rule g323 g37 g324 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg37) (by exact @boundg324) (by decide) (by decide)

def g323p0 : Rule (edge g323) :=
  labelled_rule g323 g1 g290 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 9 (by exact @boundg1) (by exact @boundg290) (by decide) (by decide)

theorem boundg323 : Universal (edge g323) 10 :=
  by_window ([g323p2, g323p0] : List (Rule (edge g323))).get 10 0 5 (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch
