import Sumner_EqualScore

namespace SumnerLocal.ThreeArmBounds.Pivot.RootedPairs04
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,9), (13,0), (13,14), (13,15)]

def g1 : Edges 15 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (9,8), (10,8), (11,8), (12,13), (12,14)]

def g2 : Edges 0 := []

def g3 : Edges 4 := [(1,0), (2,0), (3,0)]

def g4 : Edges 11 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (8,10)]

theorem boundg3 : Universal (edge g3) 6 :=
  LeafCertificates.relabel g3 PortPilot.g40 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g5 : Edges 7 := [(1,0), (2,0), (3,0), (4,5), (4,6)]

theorem boundg5 : Universal (edge g5) 8 :=
  LeafCertificates.relabel g5 PortBatch.g652 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem boundg4 : Universal (edge g4) 12 :=
  combine_pieces g4 g3 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg3) (by exact @boundg5) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 16 :=
  combine_pieces g1 g3 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 0 :=
  LeafCertificates.relabel g2 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g6 : Edges 3 := []

theorem boundg6 : Universal (edge g6) 3 :=
  LeafCertificates.relabel g6 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g4 g2) (PortOrder.four_bounds g6 g2 g4 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg4) (by exact @boundg2))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g4 g2) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case64 : Universal (edge g0) 30 :=
  SingleCatalog.equal_score ([g0p0] : List (Rule (edge g0))).get a0 15 true (by decide) (by decide) (by decide)

noncomputable def a1roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g4 g2) (PortOrder.four_bounds g6 g2 g4 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg4) (by exact @boundg2))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g4 g2) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case65 : Universal (edge g0) 30 :=
  SingleCatalog.equal_score ([g0p0] : List (Rule (edge g0))).get a1 15 true (by decide) (by decide) (by decide)

def g7 : Edges 16 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (13,12), (14,12), (15,12)]

def g8 : Edges 1 := []

def g9 : Edges 14 := [(1,2), (1,3), (1,4), (5,0), (5,6), (7,6), (8,6), (9,6), (10,0), (11,10), (12,10), (13,10)]

theorem boundg8 : Universal (edge g8) 1 :=
  LeafCertificates.relabel g8 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

def g10 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,6), (9,6)]

def g11 : Edges 4 := [(0,1), (0,2), (0,3)]

def g12 : Edges 10 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9)]

noncomputable def middle0grade : Fin 10 → ℕ := ([0, 0, 0, 0, 0, 0, 8, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g12) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g12) middle0grade 16 6 8 {6}
    [(0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g12) (edge g8) middle0grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g13 : Edges 9 := [(1,0), (5,0), (6,5), (7,5), (8,5)]

def g14 : Edges 6 := [(1,0), (2,0), (3,2), (4,2), (5,2)]

def g15 : Edges 2 := [(1,0)]

theorem boundg15 : Universal (edge g15) 2 :=
  LeafCertificates.relabel g15 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g14p2 : Rule (edge g14) :=
  labelled_rule g14 g6 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 2 (by exact @boundg6) (by exact @boundg15) (by decide) (by decide)

def g16 : Edges 5 := [(1,0), (2,0), (3,2), (4,2)]

theorem boundg16 : Universal (edge g16) 5 :=
  LeafCertificates.relabel g16 PortBatch.g358 ([1, 2, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

def g14p3 : Rule (edge g14) :=
  labelled_rule g14 g2 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg2) (by exact @boundg16) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 8 :=
  by_window ([g14p2, g14p3] : List (Rule (edge g14))).get 8 0 2 (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 9 :=
  combine_pieces g13 g14 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg14) (by exact @boundg6) (by decide) (by decide)

def g10p2 : Rule (edge g10) :=
  labelled_rule g10 g13 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg13) (by exact @boundg2) (by decide) (by decide)

def g17 : Edges 9 := [(2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5)]

def g18 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg18 : Universal (edge g18) 7 :=
  LeafCertificates.relabel g18 PortPilot.g3 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

theorem boundg17 : Universal (edge g17) 11 :=
  combine_pieces g17 g18 g3 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 6 (by exact @boundg18) (by exact @boundg3) (by decide) (by decide)

def g10p1 : Rule (edge g10) :=
  labelled_rule g10 g2 g17 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg2) (by exact @boundg17) (by decide) (by decide)

def g19 : Edges 6 := [(1,0), (1,2), (3,2), (4,2), (5,2)]

theorem boundg19 : Universal (edge g19) 10 :=
  LeafCertificates.relabel g19 PortBatch.g546 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg546) (by decide)

def g10p6 : Rule (edge g10) :=
  labelled_rule g10 g6 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 10 (by exact @boundg6) (by exact @boundg19) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 16 :=
  ScoreSeed.by_scores ([g10p2, g10p1, g10p6] : List (Rule (edge g10))).get 16 7 9 (by decide) (PortOrder.turn_middle (D:=edge g10) (E:=edge g12) (by decide) middle0 (by decide))

theorem boundg11 : Universal (edge g11) 6 :=
  LeafCertificates.relabel g11 g3 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg3) (by decide)

theorem boundg9 : Universal (edge g9) 16 :=
  combine_pieces g9 g10 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

def g7p1 : Rule (edge g7) :=
  labelled_rule g7 g8 g9 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 16 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

def g20 : Edges 15 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (8,7), (9,7), (10,7), (11,0), (12,11), (13,11), (14,11)]

def g21 : Edges 11 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (8,7), (9,7), (10,7)]

noncomputable def middle1grade : Fin 11 → ℕ := ([0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g21) 17 8 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g21) middle1grade 17 8 8 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (7,0,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g21) (edge g8) middle1grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g22 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (5,0), (7,6), (8,6), (9,6)]

theorem boundg22 : Universal (edge g22) 12 :=
  LeafCertificates.relabel g22 PendantCorners06.g140 ([5, 0, 7, 8, 9, 6, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg140) (by decide)

def g21p0 : Rule (edge g21) :=
  labelled_rule g21 g22 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg22) (by exact @boundg2) (by decide) (by decide)

def g23 : Edges 9 := [(1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5)]

theorem boundg23 : Universal (edge g23) 11 :=
  LeafCertificates.relabel g23 PendantCases.g403 ([8, 0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PendantCases.boundg403) (by decide)

def g21p1 : Rule (edge g21) :=
  labelled_rule g21 g8 g23 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 11 (by exact @boundg8) (by exact @boundg23) (by decide) (by decide)

def g24 : Edges 7 := [(1,0), (2,1), (3,0), (4,3), (5,3), (6,3)]

theorem boundg24 : Universal (edge g24) 9 :=
  LeafCertificates.relabel g24 PortBatch.g287 ([1, 0, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg287) (by decide)

def g21p2 : Rule (edge g21) :=
  labelled_rule g21 g24 g6 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg24) (by exact @boundg6) (by decide) (by decide)

def g25 : Edges 7 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1)]

theorem boundg25 : Universal (edge g25) 9 :=
  LeafCertificates.relabel g25 PendantCorners07.g48 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCorners07.boundg48) (by decide)

def g21p7 : Rule (edge g21) :=
  labelled_rule g21 g6 g25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 9 (by exact @boundg6) (by exact @boundg25) (by decide) (by decide)

def g26 : Edges 10 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,0), (7,6), (8,6), (9,6)]

def g26p1 : Rule (edge g26) :=
  labelled_rule g26 g2 g23 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg2) (by exact @boundg23) (by decide) (by decide)

def g27 : Edges 6 := [(1,0), (1,2), (2,3), (2,4), (2,5)]

theorem boundg27 : Universal (edge g27) 8 :=
  LeafCertificates.relabel g27 g14 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg14) (by decide)

def g26p6 : Rule (edge g26) :=
  labelled_rule g26 g6 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 8 (by exact @boundg6) (by exact @boundg27) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 16 :=
  by_window ([g26p1, g26p6] : List (Rule (edge g26))).get 16 0 8 (by decide) (by decide)

def g21p6 : Rule (edge g21) :=
  labelled_rule g21 g2 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 16 (by exact @boundg2) (by exact @boundg26) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 17 :=
  ScoreSeed.by_scores ([g21p0, g21p1, g21p2, g21p7, g21p6] : List (Rule (edge g21))).get 17 8 8 (by decide) middle1

theorem boundg20 : Universal (edge g20) 17 :=
  combine_pieces g20 g21 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 6 (by exact @boundg21) (by exact @boundg3) (by decide) (by decide)

def g7p7 : Rule (edge g7) :=
  labelled_rule g7 g2 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg2) (by exact @boundg20) (by decide) (by decide)

def g28 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (8,7), (9,7), (10,7)]

theorem boundg28 : Universal (edge g28) 13 :=
  LeafCertificates.relabel g28 PortBatch.g872 ([0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg872) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g7) :=
  PortOrder.labelled g7 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 13 0) (PortOrder.four 14 0 13 0)
    (PortOrder.forests g6 g2 g28 g2) (PortOrder.four_bounds g6 g2 g28 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg28) (by exact @boundg2))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g28 g2) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case66 : Universal (edge g7) 30 :=
  SingleCatalog.equal_score ([g7p1, g7p7] : List (Rule (edge g7))).get a2 15 false (by decide) (by decide) (by decide)

def g29 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (13,12), (14,12), (15,12)]

def g30 : Edges 15 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,8), (7,9), (7,10), (12,11), (13,11), (14,11)]

def g31 : Edges 4 := [(0,1), (2,1), (3,1)]

def g32 : Edges 11 := [(0,1), (2,1), (3,4), (3,5), (3,6), (8,7), (9,7), (10,7)]

theorem boundg31 : Universal (edge g31) 6 :=
  LeafCertificates.relabel g31 g11 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg11) (by decide)

def g33 : Edges 7 := [(0,1), (2,1), (4,3), (5,3), (6,3)]

theorem boundg33 : Universal (edge g33) 8 :=
  LeafCertificates.relabel g33 PortBatch.g655 ([5, 4, 6, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg32 : Universal (edge g32) 12 :=
  combine_pieces g32 g11 g33 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg11) (by exact @boundg33) (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 16 :=
  combine_pieces g30 g31 g32 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg31) (by exact @boundg32) (by decide) (by decide)

def g29p0 : Rule (edge g29) :=
  labelled_rule g29 g30 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg30) (by exact @boundg2) (by decide) (by decide)

def g34 : Edges 11 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,8), (7,9), (7,10)]

theorem boundg34 : Universal (edge g34) 12 :=
  LeafCertificates.relabel g34 g32 ([8, 7, 9, 10, 0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg32) (by decide)

noncomputable def a3roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g29) :=
  PortOrder.labelled g29 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g34 g2) (PortOrder.four_bounds g6 g2 g34 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg34) (by exact @boundg2))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g29.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g34 g2) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case67 : Universal (edge g29) 30 :=
  SingleCatalog.equal_score ([g29p0] : List (Rule (edge g29))).get a3 15 true (by decide) (by decide) (by decide)

def g35 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (13,12), (14,12), (15,12)]

def g36 : Edges 15 := [(0,1), (2,1), (3,1), (4,5), (6,5), (8,7), (9,7), (10,7), (12,11), (13,11), (14,11)]

def g37 : Edges 11 := [(0,1), (2,1), (4,3), (5,3), (6,3), (8,7), (9,7), (10,7)]

theorem boundg37 : Universal (edge g37) 12 :=
  combine_pieces g37 g3 g33 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg3) (by exact @boundg33) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 16 :=
  combine_pieces g36 g31 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg31) (by exact @boundg37) (by decide) (by decide)

def g35p0 : Rule (edge g35) :=
  labelled_rule g35 g36 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg36) (by exact @boundg2) (by decide) (by decide)

def g38 : Edges 11 := [(0,1), (2,1), (3,1), (4,5), (6,5), (8,7), (9,7), (10,7)]

theorem boundg38 : Universal (edge g38) 12 :=
  LeafCertificates.relabel g38 g37 ([4, 3, 5, 6, 0, 1, 2, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @boundg37) (by decide)

noncomputable def a4roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g35) :=
  PortOrder.labelled g35 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g38 g2) (PortOrder.four_bounds g6 g2 g38 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg38) (by exact @boundg2))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g35.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g38 g2) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case68 : Universal (edge g35) 30 :=
  SingleCatalog.equal_score ([g35p0] : List (Rule (edge g35))).get a4 15 true (by decide) (by decide) (by decide)

noncomputable def a5roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g35) :=
  PortOrder.labelled g35 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g38 g2) (PortOrder.four_bounds g6 g2 g38 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg38) (by exact @boundg2))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g35.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g38 g2) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case69 : Universal (edge g35) 30 :=
  SingleCatalog.equal_score ([g35p0] : List (Rule (edge g35))).get a5 15 true (by decide) (by decide) (by decide)

def g39 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (8,11), (12,0), (13,12), (14,12), (15,12)]

def g40 : Edges 15 := [(0,1), (2,1), (3,1), (5,4), (5,6), (7,8), (7,9), (7,10), (12,11), (13,11), (14,11)]

def g41 : Edges 11 := [(1,0), (1,2), (3,4), (3,5), (3,6), (8,7), (9,7), (10,7)]

theorem boundg41 : Universal (edge g41) 12 :=
  LeafCertificates.relabel g41 g34 ([4, 5, 6, 1, 0, 2, 3, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg34) (by decide)

theorem boundg40 : Universal (edge g40) 16 :=
  combine_pieces g40 g31 g41 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg31) (by exact @boundg41) (by decide) (by decide)

def g39p0 : Rule (edge g39) :=
  labelled_rule g39 g40 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg40) (by exact @boundg2) (by decide) (by decide)

def g42 : Edges 11 := [(0,1), (2,1), (3,1), (5,4), (5,6), (7,8), (7,9), (7,10)]

theorem boundg42 : Universal (edge g42) 12 :=
  LeafCertificates.relabel g42 g41 ([8, 7, 9, 10, 0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg41) (by decide)

noncomputable def a6roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g39) :=
  PortOrder.labelled g39 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g42 g2) (PortOrder.four_bounds g6 g2 g42 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg42) (by exact @boundg2))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g39.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g42 g2) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case70 : Universal (edge g39) 30 :=
  SingleCatalog.equal_score ([g39p0] : List (Rule (edge g39))).get a6 15 true (by decide) (by decide) (by decide)

def g43 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (13,12), (14,12), (15,12)]

def g44 : Edges 15 := [(0,1), (2,1), (3,1), (5,4), (5,6), (8,7), (9,7), (10,7), (12,11), (13,11), (14,11)]

theorem boundg44 : Universal (edge g44) 16 :=
  LeafCertificates.relabel g44 g1 ([1, 0, 2, 3, 13, 12, 14, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg1) (by decide)

def g43p0 : Rule (edge g43) :=
  labelled_rule g43 g44 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg44) (by exact @boundg2) (by decide) (by decide)

def g45 : Edges 11 := [(0,1), (2,1), (3,1), (5,4), (5,6), (8,7), (9,7), (10,7)]

theorem boundg45 : Universal (edge g45) 12 :=
  LeafCertificates.relabel g45 g4 ([1, 0, 2, 3, 9, 8, 10, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg4) (by decide)

noncomputable def a7roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g43) :=
  PortOrder.labelled g43 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g45 g2) (PortOrder.four_bounds g6 g2 g45 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg45) (by exact @boundg2))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g43.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g45 g2) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case71 : Universal (edge g43) 30 :=
  SingleCatalog.equal_score ([g43p0] : List (Rule (edge g43))).get a7 15 true (by decide) (by decide) (by decide)

noncomputable def a8roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g43) :=
  PortOrder.labelled g43 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g45 g2) (PortOrder.four_bounds g6 g2 g45 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg45) (by exact @boundg2))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g43.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g45 g2) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case72 : Universal (edge g43) 30 :=
  SingleCatalog.equal_score ([g43p0] : List (Rule (edge g43))).get a8 15 true (by decide) (by decide) (by decide)

def g46 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (13,12), (14,12), (15,12)]

def g47 : Edges 15 := [(1,0), (1,2), (1,3), (4,5), (6,5), (7,8), (7,9), (7,10), (12,11), (13,11), (14,11)]

theorem boundg47 : Universal (edge g47) 16 :=
  LeafCertificates.relabel g47 g40 ([0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg40) (by decide)

def g46p0 : Rule (edge g46) :=
  labelled_rule g46 g47 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg47) (by exact @boundg2) (by decide) (by decide)

def g48 : Edges 11 := [(1,0), (1,2), (1,3), (4,5), (6,5), (7,8), (7,9), (7,10)]

theorem boundg48 : Universal (edge g48) 12 :=
  LeafCertificates.relabel g48 g45 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg45) (by decide)

noncomputable def a9roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g46) :=
  PortOrder.labelled g46 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g48 g2) (PortOrder.four_bounds g6 g2 g48 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg48) (by exact @boundg2))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g46.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g48 g2) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case73 : Universal (edge g46) 30 :=
  SingleCatalog.equal_score ([g46p0] : List (Rule (edge g46))).get a9 15 true (by decide) (by decide) (by decide)

def g49 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (13,12), (14,12), (15,12)]

def g50 : Edges 15 := [(1,0), (1,2), (1,3), (4,5), (6,5), (8,7), (9,7), (10,7), (12,11), (13,11), (14,11)]

theorem boundg50 : Universal (edge g50) 16 :=
  LeafCertificates.relabel g50 g30 ([8, 7, 9, 10, 4, 5, 6, 1, 0, 2, 3, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg30) (by decide)

def g49p0 : Rule (edge g49) :=
  labelled_rule g49 g50 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg50) (by exact @boundg2) (by decide) (by decide)

def g51 : Edges 11 := [(1,0), (1,2), (1,3), (4,5), (6,5), (8,7), (9,7), (10,7)]

theorem boundg51 : Universal (edge g51) 12 :=
  LeafCertificates.relabel g51 g42 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg42) (by decide)

noncomputable def a10roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g49) :=
  PortOrder.labelled g49 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g51 g2) (PortOrder.four_bounds g6 g2 g51 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg51) (by exact @boundg2))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g49.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g51 g2) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case74 : Universal (edge g49) 30 :=
  SingleCatalog.equal_score ([g49p0] : List (Rule (edge g49))).get a10 15 true (by decide) (by decide) (by decide)

noncomputable def a11roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g49) :=
  PortOrder.labelled g49 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g51 g2) (PortOrder.four_bounds g6 g2 g51 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg51) (by exact @boundg2))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g49.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g51 g2) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case75 : Universal (edge g49) 30 :=
  SingleCatalog.equal_score ([g49p0] : List (Rule (edge g49))).get a11 15 true (by decide) (by decide) (by decide)

def g52 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (8,11), (12,0), (13,12), (14,12), (15,12)]

def g53 : Edges 15 := [(1,0), (1,2), (1,3), (5,4), (5,6), (7,8), (7,9), (7,10), (12,11), (13,11), (14,11)]

theorem boundg53 : Universal (edge g53) 16 :=
  LeafCertificates.relabel g53 g50 ([8, 7, 9, 10, 4, 5, 6, 11, 12, 13, 14, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg50) (by decide)

def g52p0 : Rule (edge g52) :=
  labelled_rule g52 g53 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg53) (by exact @boundg2) (by decide) (by decide)

def g54 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (5,6), (7,8), (7,9), (7,10)]

theorem boundg54 : Universal (edge g54) 12 :=
  LeafCertificates.relabel g54 g38 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg38) (by decide)

noncomputable def a12roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g52) :=
  PortOrder.labelled g52 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g54 g2) (PortOrder.four_bounds g6 g2 g54 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg54) (by exact @boundg2))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g52.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g54 g2) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case76 : Universal (edge g52) 30 :=
  SingleCatalog.equal_score ([g52p0] : List (Rule (edge g52))).get a12 15 true (by decide) (by decide) (by decide)

def g55 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (13,12), (14,12), (15,12)]

def g56 : Edges 15 := [(1,0), (1,2), (1,3), (5,4), (5,6), (8,7), (9,7), (10,7), (12,11), (13,11), (14,11)]

theorem boundg56 : Universal (edge g56) 16 :=
  LeafCertificates.relabel g56 g47 ([12, 11, 13, 14, 4, 5, 6, 1, 0, 2, 3, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg47) (by decide)

def g55p0 : Rule (edge g55) :=
  labelled_rule g55 g56 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg56) (by exact @boundg2) (by decide) (by decide)

def g57 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (5,6), (8,7), (9,7), (10,7)]

theorem boundg57 : Universal (edge g57) 12 :=
  LeafCertificates.relabel g57 g51 ([8, 7, 9, 10, 4, 5, 6, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg51) (by decide)

noncomputable def a13roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g55) :=
  PortOrder.labelled g55 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g57 g2) (PortOrder.four_bounds g6 g2 g57 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg57) (by exact @boundg2))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g55.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g57 g2) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case77 : Universal (edge g55) 30 :=
  SingleCatalog.equal_score ([g55p0] : List (Rule (edge g55))).get a13 15 true (by decide) (by decide) (by decide)

noncomputable def a14roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a14 : PortOrder.Rule (edge g55) :=
  PortOrder.labelled g55 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g57 g2) (PortOrder.four_bounds g6 g2 g57 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg57) (by exact @boundg2))
    a14roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g55.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g57 g2) p)) (a14roles e.1) (a14roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case78 : Universal (edge g55) 30 :=
  SingleCatalog.equal_score ([g55p0] : List (Rule (edge g55))).get a14 15 true (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.RootedPairs04
