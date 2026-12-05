import Sumner_ShortWindow

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortT2Group3
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g1 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (9,10), (9,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

def g2 : Edges 1 := []

theorem boundg2 : Universal (edge g2) 1 :=
  LeafCertificates.relabel g2 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g1) 32 10 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1) middle0grade 32 10 17 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,6,true,0), (15,12,true,0), (13,12,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1) (edge g2) middle0grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g3 : Edges 17 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (9,8), (10,8), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g4 : Edges 0 := []

def g5 : Edges 4 := [(0,1), (2,1), (3,1)]

def g6 : Edges 13 := [(0,1), (2,1), (3,1), (5,4), (6,4), (7,8), (7,9), (10,7), (10,11), (10,12)]

theorem boundg5 : Universal (edge g5) 6 :=
  LeafCertificates.relabel g5 PortPilot.g40 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g7 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g8 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

def g9 : Edges 3 := [(1,0), (2,0)]

theorem boundg8 : Universal (edge g8) 8 :=
  LeafCertificates.relabel g8 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg9 : Universal (edge g9) 4 :=
  LeafCertificates.relabel g9 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg7 : Universal (edge g7) 10 :=
  combine_pieces g7 g8 g9 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 14 :=
  combine_pieces g6 g5 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg5) (by exact @boundg7) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 18 :=
  combine_pieces g3 g5 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 0 :=
  LeafCertificates.relabel g4 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g10 : Edges 17 := [(2,1), (3,1), (4,0), (4,5), (6,5), (7,5), (8,0), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g11 : Edges 14 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (7,5), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

noncomputable def middle1grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g11) 24 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g11) middle1grade 24 10 12 {8}
    [(0,8,true,0), (9,8,true,0), (11,8,false,0), (1,0,false,0), (5,0,false,0), (12,11,true,0), (13,11,true,0), (2,1,true,0), (6,5,false,0), (3,2,false,0), (4,2,false,0), (7,5,false,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g11) (edge g2) middle1grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g11p0 : Rule (edge g11) :=
  labelled_rule g11 g6 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg6) (by exact @boundg4) (by decide) (by decide)

def g12 : Edges 13 := [(2,1), (3,1), (4,0), (5,4), (6,4), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g13 : Edges 10 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (7,8), (7,9)]

def g14 : Edges 3 := [(0,1), (0,2)]

def g15 : Edges 6 := [(1,0), (2,1), (3,1)]

theorem boundg14 : Universal (edge g14) 4 :=
  LeafCertificates.relabel g14 g9 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg9) (by decide)

theorem boundg15 : Universal (edge g15) 6 :=
  LeafCertificates.relabel g15 PortBatch.g389 ([1, 0, 4, 5, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg389) (by decide)

def g13p4 : Rule (edge g13) :=
  labelled_rule g13 g14 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg14) (by exact @boundg15) (by decide) (by decide)

def g16 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6)]

def g17 : Edges 7 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6)]

def g18 : Edges 2 := []

def g17p4 : Rule (edge g17) :=
  labelled_rule g17 g4 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg15) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 2 :=
  LeafCertificates.relabel g18 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

noncomputable def a0roles : Fin 7 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 3 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g17) :=
  PortOrder.labelled g17 (PortOrder.four 2 0 3 0) (PortOrder.four 2 0 4 0) (PortOrder.four 5 0 4 0)
    (PortOrder.forests g18 g4 g14 g4) (PortOrder.four_bounds g18 g4 g14 g4 (by exact @boundg18) (by exact @boundg4) (by exact @boundg14) (by exact @boundg4))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g17.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g18 g4 g14 g4) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 11 :=
  PortOrder.by_crossing ([g17p4] : List (Rule (edge g17))).get ([a0] : List (PortOrder.Rule (edge g17))).get 11 5 (by decide) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 11 :=
  combine_pieces g16 g17 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @boundg17) (by exact @boundg18) (by decide) (by decide)

def g13p7 : Rule (edge g13) :=
  labelled_rule g13 g4 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg4) (by exact @boundg16) (by decide) (by decide)

def g19 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg19 : Universal (edge g19) 10 :=
  LeafCertificates.relabel g19 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

def g13p1 : Rule (edge g13) :=
  labelled_rule g13 g18 g19 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 10 (by exact @boundg18) (by exact @boundg19) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 14 :=
  by_window ([g13p4, g13p7, g13p1] : List (Rule (edge g13))).get 14 0 6 (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 14 :=
  combine_pieces g12 g13 g9 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg13) (by exact @boundg9) (by decide) (by decide)

def g11p1 : Rule (edge g11) :=
  labelled_rule g11 g4 g12 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg4) (by exact @boundg12) (by decide) (by decide)

def g20 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (7,5)]

def g21 : Edges 8 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (7,5)]

def g22 : Edges 8 := [(0,1), (0,5), (2,1), (2,3), (2,4), (5,6), (5,7)]

noncomputable def middle2grade : Fin 8 → ℕ := ([0, 0, 0, 0, 0, 6, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g22) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g22) middle2grade 13 5 6 {5}
    [(0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (6,5,true,0), (7,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g22) (edge g2) middle2grade {5} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g23 : Edges 7 := [(1,0), (4,0), (5,4), (6,4)]

def g24 : Edges 5 := [(1,0), (2,0), (3,2), (4,2)]

theorem boundg24 : Universal (edge g24) 5 :=
  LeafCertificates.relabel g24 PortBatch.g358 ([1, 2, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

theorem boundg23 : Universal (edge g23) 7 :=
  combine_pieces g23 g24 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg24) (by exact @boundg18) (by decide) (by decide)

def g21p2 : Rule (edge g21) :=
  labelled_rule g21 g23 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg23) (by exact @boundg4) (by decide) (by decide)

def g25 : Edges 7 := [(2,1), (3,1), (4,0), (5,4), (6,4)]

def g26 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg26 : Universal (edge g26) 5 :=
  LeafCertificates.relabel g26 PortPilot.g16 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

theorem boundg25 : Universal (edge g25) 8 :=
  combine_pieces g25 g26 g9 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3]).get
    5 4 (by exact @boundg26) (by exact @boundg9) (by decide) (by decide)

def g21p1 : Rule (edge g21) :=
  labelled_rule g21 g4 g25 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg25) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 13 :=
  ScoreSeed.by_scores ([g21p2, g21p1] : List (Rule (edge g21))).get 13 6 7 (by decide) (PortOrder.turn_middle (D:=edge g21) (E:=edge g22) (by decide) middle2 (by decide))

theorem boundg20 : Universal (edge g20) 13 :=
  combine_pieces g20 g21 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    13 2 (by exact @boundg21) (by exact @boundg18) (by decide) (by decide)

def g11p8 : Rule (edge g11) :=
  labelled_rule g11 g14 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 13 (by exact @boundg14) (by exact @boundg20) (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 24 :=
  ScoreSeed.by_scores ([g11p0, g11p1, g11p8] : List (Rule (edge g11))).get 24 10 12 (by decide) middle1

theorem boundg10 : Universal (edge g10) 24 :=
  combine_pieces g10 g11 g9 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 4 (by exact @boundg11) (by exact @boundg9) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g4 g10 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg10) (by decide) (by decide)

def g27 : Edges 14 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (11,9)]

def g28 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (11,9)]

def g29 : Edges 7 := [(0,1), (2,1), (3,1), (5,4), (6,4)]

theorem boundg29 : Universal (edge g29) 8 :=
  LeafCertificates.relabel g29 PortBatch.g655 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

noncomputable def a1roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 7 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g28) :=
  PortOrder.labelled g28 (PortOrder.four 0 3 7 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 11 8 0)
    (PortOrder.forests g4 g9 g29 g4) (PortOrder.four_bounds g4 g9 g29 g4 (by exact @boundg4) (by exact @boundg9) (by exact @boundg29) (by exact @boundg4))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g28.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g9 g29 g4) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g30 : Edges 8 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5)]

theorem boundg30 : Universal (edge g30) 10 :=
  LeafCertificates.relabel g30 PortBatch.g541 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg541) (by decide)

noncomputable def a2roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 8 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g28) :=
  PortOrder.labelled g28 (PortOrder.four 2 0 8 0) (PortOrder.four 2 0 10 0) (PortOrder.four 10 0 10 0)
    (PortOrder.forests g18 g4 g30 g4) (PortOrder.four_bounds g18 g4 g30 g4 (by exact @boundg18) (by exact @boundg4) (by exact @boundg30) (by exact @boundg4))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g28.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g18 g4 g30 g4) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g28))).get ([a1, a2] : List (PortOrder.Rule (edge g28))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 22 :=
  combine_pieces g27 g28 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    22 2 (by exact @boundg28) (by exact @boundg18) (by decide) (by decide)

def g0p12 : Rule (edge g0) :=
  labelled_rule g0 g14 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 22 (by exact @boundg14) (by exact @boundg27) (by decide) (by decide)

theorem proofr61s1 : Universal (edge g0) 32 :=
  ScoreSeed.by_scores ([g0p0, g0p1, g0p12] : List (Rule (edge g0))).get 32 14 21 (by decide) (PortOrder.turn_middle (D:=edge g0) (E:=edge g1) (by decide) middle0 (by decide))

theorem fixed61s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g51) 0 2 true) 32 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr61s1) (by decide)

def cell61s1 : ShortWindow.Cell := ⟨61,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g50) 9 true (edge ForkSavingsGroup3.g51) 0
    ForkSavingsGroup3.site061Labels ForkSavingsGroup3.site061Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed61s1)⟩

def g31 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g32 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (2,1), (2,3), (2,4), (5,6), (7,6), (8,6), (10,9), (11,9), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle3grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g32) 32 10 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g32) middle3grade 32 10 17 {15}
    [(12,15,false,0), (0,12,false,0), (13,12,false,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (6,5,true,0), (3,2,true,0), (4,2,true,0), (10,9,false,0), (11,9,false,0), (7,6,false,0), (8,6,false,0), (14,12,false,0), (16,15,true,0), (17,15,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g32) (edge g2) middle3grade {15} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g33 : Edges 17 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (8,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g34 : Edges 13 := [(1,0), (1,2), (1,3), (4,5), (4,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g35 : Edges 4 := [(1,0), (1,2), (1,3)]

def g36 : Edges 9 := [(0,1), (0,2), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg35 : Universal (edge g35) 6 :=
  LeafCertificates.relabel g35 g5 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg5) (by decide)

def g37 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg37 : Universal (edge g37) 8 :=
  LeafCertificates.relabel g37 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg36 : Universal (edge g36) 10 :=
  combine_pieces g36 g37 g14 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg37) (by exact @boundg14) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 14 :=
  combine_pieces g34 g35 g36 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg35) (by exact @boundg36) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 18 :=
  combine_pieces g33 g5 g34 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg5) (by exact @boundg34) (by decide) (by decide)

def g31p0 : Rule (edge g31) :=
  labelled_rule g31 g33 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg33) (by exact @boundg4) (by decide) (by decide)

def g38 : Edges 17 := [(2,1), (3,1), (4,0), (5,4), (5,6), (5,7), (8,0), (8,9), (8,10), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g39 : Edges 14 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (5,7), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g40 : Edges 13 := [(1,0), (4,0), (4,5), (4,6), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g41 : Edges 11 := [(1,0), (2,0), (2,3), (2,4), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g42 : Edges 10 := [(1,0), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g43 : Edges 8 := [(1,0), (2,0), (2,3), (2,4), (5,2), (6,5), (7,5)]

def g44 : Edges 4 := [(1,0)]

theorem boundg44 : Universal (edge g44) 4 :=
  LeafCertificates.relabel g44 PortPilot.g63 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg63) (by decide)

def g43p2 : Rule (edge g43) :=
  labelled_rule g43 g9 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg9) (by exact @boundg44) (by decide) (by decide)

def g45 : Edges 5 := [(1,0), (2,0), (2,3), (2,4)]

theorem boundg45 : Universal (edge g45) 8 :=
  LeafCertificates.relabel g45 PortBatch.g33 ([2, 3, 1, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

def g43p5 : Rule (edge g43) :=
  labelled_rule g43 g18 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg18) (by exact @boundg45) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 12 :=
  by_window ([g43p2, g43p5] : List (Rule (edge g43))).get 12 2 4 (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 12 :=
  combine_pieces g42 g43 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 2 (by exact @boundg43) (by exact @boundg18) (by decide) (by decide)

def g41p2 : Rule (edge g41) :=
  labelled_rule g41 g4 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg42) (by decide) (by decide)

def g46 : Edges 7 := [(1,0), (2,0), (2,3), (2,4)]

theorem boundg46 : Universal (edge g46) 8 :=
  LeafCertificates.relabel g46 PendantCases.g889 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg889) (by decide)

def g41p5 : Rule (edge g41) :=
  labelled_rule g41 g9 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg9) (by exact @boundg46) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 16 :=
  by_window ([g41p2, g41p5] : List (Rule (edge g41))).get 16 0 8 (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 16 :=
  combine_pieces g40 g41 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg41) (by exact @boundg18) (by decide) (by decide)

def g39p2 : Rule (edge g39) :=
  labelled_rule g39 g4 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg40) (by decide) (by decide)

def g47 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (5,7)]

def g48 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (5,7)]

theorem boundg48 : Universal (edge g48) 12 :=
  LeafCertificates.relabel g48 PortBatch.g661 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg661) (by decide)

theorem boundg47 : Universal (edge g47) 12 :=
  combine_pieces g47 g48 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @boundg48) (by exact @boundg18) (by decide) (by decide)

def g39p8 : Rule (edge g39) :=
  labelled_rule g39 g9 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg9) (by exact @boundg47) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 24 :=
  by_window ([g39p2, g39p8] : List (Rule (edge g39))).get 24 0 12 (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 24 :=
  combine_pieces g38 g39 g9 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 4 (by exact @boundg39) (by exact @boundg9) (by decide) (by decide)

def g31p1 : Rule (edge g31) :=
  labelled_rule g31 g4 g38 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg38) (by decide) (by decide)

def g49 : Edges 14 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11)]

def g50 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11)]

def g51 : Edges 8 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7)]

theorem boundg51 : Universal (edge g51) 10 :=
  LeafCertificates.relabel g51 PendantCorners06.g116 ([5, 0, 6, 7, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg116) (by decide)

noncomputable def a3roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 8 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g50) :=
  PortOrder.labelled g50 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g4 g18 g51 g4) (PortOrder.four_bounds g4 g18 g51 g4 (by exact @boundg4) (by exact @boundg18) (by exact @boundg51) (by exact @boundg4))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g50.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g18 g51 g4) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g50))).get ([a3] : List (PortOrder.Rule (edge g50))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 22 :=
  combine_pieces g49 g50 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    22 2 (by exact @boundg50) (by exact @boundg18) (by decide) (by decide)

def g31p12 : Rule (edge g31) :=
  labelled_rule g31 g9 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 22 (by exact @boundg9) (by exact @boundg49) (by decide) (by decide)

theorem proofr62s0 : Universal (edge g31) 32 :=
  ScoreSeed.by_scores ([g31p0, g31p1, g31p12] : List (Rule (edge g31))).get 32 14 21 (by decide) (PortOrder.turn_middle (D:=edge g31) (E:=edge g32) (by decide) middle3 (by decide))

theorem fixed62s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g62) 0 2 false) 32 :=
  SingleCatalog.placed _ g31 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr62s0) (by decide)

def cell62s0 : ShortWindow.Cell := ⟨62,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g61) 9 true (edge ForkSavingsGroup3.g62) 0
    ForkSavingsGroup3.site062Labels ForkSavingsGroup3.site062Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed62s0)⟩

def g52 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g53 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (2,1), (2,3), (2,4), (5,6), (7,6), (8,6), (9,10), (9,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle4grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g53) 32 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g53) middle4grade 32 11 17 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,true,0), (15,12,true,0), (13,12,false,0), (3,2,true,0), (4,2,true,0), (16,15,true,0), (17,15,true,0), (7,6,false,0), (8,6,false,0), (14,12,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g53) (edge g2) middle4grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g54 : Edges 17 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (10,8), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg54 : Universal (edge g54) 18 :=
  LeafCertificates.relabel g54 g33 ([4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 14, 15, 16, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg33) (by decide)

def g52p0 : Rule (edge g52) :=
  labelled_rule g52 g54 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg54) (by exact @boundg4) (by decide) (by decide)

def g55 : Edges 17 := [(2,1), (3,1), (4,0), (5,4), (5,6), (5,7), (8,0), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g56 : Edges 14 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (7,5), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g57 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (7,5)]

def g58 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (7,5)]

def g58p2 : Rule (edge g58) :=
  labelled_rule g58 g4 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg23) (by decide) (by decide)

def g58p1 : Rule (edge g58) :=
  labelled_rule g58 g14 g26 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 5 (by exact @boundg14) (by exact @boundg26) (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 11 :=
  by_window ([g58p2, g58p1] : List (Rule (edge g58))).get 11 0 5 (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 11 :=
  combine_pieces g57 g58 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg58) (by exact @boundg18) (by decide) (by decide)

def g56p8 : Rule (edge g56) :=
  labelled_rule g56 g9 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg9) (by exact @boundg57) (by decide) (by decide)

def g59 : Edges 13 := [(1,0), (4,0), (5,4), (6,4), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g60 : Edges 11 := [(1,0), (2,0), (3,2), (4,2), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g61 : Edges 7 := [(1,0), (2,0), (3,2), (4,2)]

theorem boundg61 : Universal (edge g61) 7 :=
  LeafCertificates.relabel g61 g23 ([0, 1, 4, 5, 6, 2, 3]).get false (by decide) (by decide) (by exact @boundg23) (by decide)

def g60p5 : Rule (edge g60) :=
  labelled_rule g60 g9 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg9) (by exact @boundg61) (by decide) (by decide)

def g62 : Edges 10 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g62p4 : Rule (edge g62) :=
  labelled_rule g62 g9 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg9) (by exact @boundg15) (by decide) (by decide)

def g63 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg63 : Universal (edge g63) 10 :=
  LeafCertificates.relabel g63 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

def g62p1 : Rule (edge g62) :=
  labelled_rule g62 g18 g63 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 10 (by exact @boundg18) (by exact @boundg63) (by decide) (by decide)

def g64 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (8,7)]

def g65 : Edges 2 := [(1,0)]

theorem boundg65 : Universal (edge g65) 2 :=
  LeafCertificates.relabel g65 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g64p4 : Rule (edge g64) :=
  labelled_rule g64 g65 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg65) (by exact @boundg15) (by decide) (by decide)

def g66 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3), (7,6)]

def g67 : Edges 5 := [(1,0), (2,1)]

theorem boundg67 : Universal (edge g67) 5 :=
  LeafCertificates.relabel g67 PortBatch.g393 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg393) (by decide)

def g66p3 : Rule (edge g66) :=
  labelled_rule g66 g65 g67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg65) (by exact @boundg67) (by decide) (by decide)

def g68 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (5,4)]

theorem boundg68 : Universal (edge g68) 8 :=
  LeafCertificates.relabel g68 PortBatch.g119 ([2, 1, 3, 4, 0, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

def g66p1 : Rule (edge g66) :=
  labelled_rule g66 g2 g68 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 8 (by exact @boundg2) (by exact @boundg68) (by decide) (by decide)

def g69 : Edges 7 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3)]

theorem boundg69 : Universal (edge g69) 9 :=
  LeafCertificates.relabel g69 PortBatch.g392 ([1, 0, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg392) (by decide)

def g66p7 : Rule (edge g66) :=
  labelled_rule g66 g4 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ())]).get
    0 9 (by exact @boundg4) (by exact @boundg69) (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 10 :=
  by_window ([g66p3, g66p1, g66p7] : List (Rule (edge g66))).get 10 0 5 (by decide) (by decide)

def g64p2 : Rule (edge g64) :=
  labelled_rule g64 g4 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg66) (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 12 :=
  by_window ([g64p4, g64p2] : List (Rule (edge g64))).get 12 0 6 (by decide) (by decide)

def g62p8 : Rule (edge g62) :=
  labelled_rule g62 g4 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg64) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 14 :=
  by_window ([g62p4, g62p1, g62p8] : List (Rule (edge g62))).get 14 0 6 (by decide) (by decide)

def g60p1 : Rule (edge g60) :=
  labelled_rule g60 g4 g62 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg4) (by exact @boundg62) (by decide) (by decide)

def g60p2 : Rule (edge g60) :=
  labelled_rule g60 g18 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 12 (by exact @boundg18) (by exact @boundg43) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 16 :=
  by_window ([g60p5, g60p1, g60p2] : List (Rule (edge g60))).get 16 0 7 (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 16 :=
  combine_pieces g59 g60 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg60) (by exact @boundg18) (by decide) (by decide)

def g56p2 : Rule (edge g56) :=
  labelled_rule g56 g4 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg59) (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 22 :=
  by_window ([g56p8, g56p2] : List (Rule (edge g56))).get 22 0 11 (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 22 :=
  combine_pieces g55 g56 g9 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 4 (by exact @boundg56) (by exact @boundg9) (by decide) (by decide)

def g52p1 : Rule (edge g52) :=
  labelled_rule g52 g4 g55 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @boundg4) (by exact @boundg55) (by decide) (by decide)

def g70 : Edges 14 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9)]

def g71 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9)]

def g72 : Edges 12 := [(0,1), (0,5), (0,9), (2,1), (2,3), (2,4), (5,6), (7,6), (8,6), (9,10), (9,11)]

noncomputable def middle5grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g72) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g72) middle5grade 21 9 11 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (2,1,false,0), (6,5,true,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,6,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g72) (edge g2) middle5grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g73 : Edges 11 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (10,8)]

def g74 : Edges 7 := [(1,0), (1,2), (1,3), (5,4), (6,4)]

theorem boundg74 : Universal (edge g74) 8 :=
  LeafCertificates.relabel g74 PortBatch.g652 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem boundg73 : Universal (edge g73) 12 :=
  combine_pieces g73 g5 g74 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg5) (by exact @boundg74) (by decide) (by decide)

def g71p0 : Rule (edge g71) :=
  labelled_rule g71 g73 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg73) (by exact @boundg4) (by decide) (by decide)

def g75 : Edges 11 := [(2,1), (3,1), (4,0), (5,4), (5,6), (5,7), (8,0), (9,8), (10,8)]

theorem boundg75 : Universal (edge g75) 12 :=
  combine_pieces g75 g58 g9 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg58) (by exact @boundg9) (by decide) (by decide)

def g71p1 : Rule (edge g71) :=
  labelled_rule g71 g4 g75 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg75) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 21 :=
  ScoreSeed.by_scores ([g71p0, g71p1] : List (Rule (edge g71))).get 21 9 11 (by decide) (PortOrder.turn_middle (D:=edge g71) (E:=edge g72) (by decide) middle5 (by decide))

theorem boundg70 : Universal (edge g70) 21 :=
  combine_pieces g70 g71 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    21 2 (by exact @boundg71) (by exact @boundg18) (by decide) (by decide)

def g52p12 : Rule (edge g52) :=
  labelled_rule g52 g9 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg9) (by exact @boundg70) (by decide) (by decide)

theorem proofr63s0 : Universal (edge g52) 32 :=
  ScoreSeed.by_scores ([g52p0, g52p1, g52p12] : List (Rule (edge g52))).get 32 14 20 (by decide) (PortOrder.turn_middle (D:=edge g52) (E:=edge g53) (by decide) middle4 (by decide))

theorem fixed63s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g66) 0 2 false) 32 :=
  SingleCatalog.placed _ g52 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr63s0) (by decide)

def cell63s0 : ShortWindow.Cell := ⟨63,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g65) 9 true (edge ForkSavingsGroup3.g66) 0
    ForkSavingsGroup3.site063Labels ForkSavingsGroup3.site063Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed63s0)⟩

def g76 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g77 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (2,1), (2,3), (2,4), (5,6), (7,6), (8,6), (9,10), (9,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

noncomputable def middle6grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g77) 32 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g77) middle6grade 32 11 17 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,true,0), (15,12,true,0), (13,12,false,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,6,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g77) (edge g2) middle6grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g78 : Edges 17 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (10,8), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g79 : Edges 13 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,8), (7,9), (10,7), (10,11), (10,12)]

theorem boundg79 : Universal (edge g79) 14 :=
  combine_pieces g79 g35 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg35) (by exact @boundg7) (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 18 :=
  combine_pieces g78 g5 g79 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg5) (by exact @boundg79) (by decide) (by decide)

def g76p0 : Rule (edge g76) :=
  labelled_rule g76 g78 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg78) (by exact @boundg4) (by decide) (by decide)

def g80 : Edges 17 := [(2,1), (3,1), (4,0), (5,4), (5,6), (5,7), (8,0), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g81 : Edges 14 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (7,5), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g81p8 : Rule (edge g81) :=
  labelled_rule g81 g14 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg14) (by exact @boundg57) (by decide) (by decide)

def g82 : Edges 13 := [(1,0), (4,0), (5,4), (6,4), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g83 : Edges 11 := [(1,0), (2,0), (3,2), (4,2), (5,0), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g83p5 : Rule (edge g83) :=
  labelled_rule g83 g14 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg14) (by exact @boundg61) (by decide) (by decide)

def g84 : Edges 10 := [(1,0), (2,0), (3,2), (4,2), (5,0), (5,6), (5,7)]

def g85 : Edges 8 := [(1,0), (2,0), (3,2), (4,2), (5,0), (5,6), (5,7)]

def g86 : Edges 8 := [(0,1), (0,2), (0,5), (2,3), (2,4), (6,5), (7,5)]

noncomputable def middle7grade : Fin 8 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g86) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g86) middle7grade 12 5 6 {2}
    [(0,2,false,0), (1,0,true,0), (5,0,true,0), (6,5,false,0), (7,5,false,0), (3,2,true,0), (4,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g86) (edge g2) middle7grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g87 : Edges 7 := [(2,1), (3,1), (4,5), (4,6)]

def g88 : Edges 4 := [(1,2), (1,3)]

theorem boundg88 : Universal (edge g88) 4 :=
  LeafCertificates.relabel g88 PortBatch.g550 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

theorem boundg87 : Universal (edge g87) 7 :=
  combine_pieces g87 g9 g88 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3]).get
    4 4 (by exact @boundg9) (by exact @boundg88) (by decide) (by decide)

def g85p0 : Rule (edge g85) :=
  labelled_rule g85 g87 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg87) (by exact @boundg4) (by decide) (by decide)

def g85p5 : Rule (edge g85) :=
  labelled_rule g85 g4 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg61) (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 12 :=
  ScoreSeed.by_scores ([g85p0, g85p5] : List (Rule (edge g85))).get 12 5 6 (by decide) (PortOrder.turn_middle (D:=edge g85) (E:=edge g86) (by decide) middle7 (by decide))

theorem boundg84 : Universal (edge g84) 12 :=
  combine_pieces g84 g85 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @boundg85) (by exact @boundg18) (by decide) (by decide)

def g83p8 : Rule (edge g83) :=
  labelled_rule g83 g4 g84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg84) (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 16 :=
  by_window ([g83p5, g83p8] : List (Rule (edge g83))).get 16 0 7 (by decide) (by decide)

theorem boundg82 : Universal (edge g82) 16 :=
  combine_pieces g82 g83 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg83) (by exact @boundg18) (by decide) (by decide)

def g81p2 : Rule (edge g81) :=
  labelled_rule g81 g4 g82 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg82) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 22 :=
  by_window ([g81p8, g81p2] : List (Rule (edge g81))).get 22 0 11 (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 22 :=
  combine_pieces g80 g81 g9 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 4 (by exact @boundg81) (by exact @boundg9) (by decide) (by decide)

def g76p1 : Rule (edge g76) :=
  labelled_rule g76 g4 g80 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @boundg4) (by exact @boundg80) (by decide) (by decide)

def g76p12 : Rule (edge g76) :=
  labelled_rule g76 g14 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg14) (by exact @boundg70) (by decide) (by decide)

theorem proofr63s1 : Universal (edge g76) 32 :=
  ScoreSeed.by_scores ([g76p0, g76p1, g76p12] : List (Rule (edge g76))).get 32 14 20 (by decide) (PortOrder.turn_middle (D:=edge g76) (E:=edge g77) (by decide) middle6 (by decide))

theorem fixed63s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g66) 0 2 true) 32 :=
  SingleCatalog.placed _ g76 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr63s1) (by decide)

def cell63s1 : ShortWindow.Cell := ⟨63,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g65) 9 true (edge ForkSavingsGroup3.g66) 0
    ForkSavingsGroup3.site063Labels ForkSavingsGroup3.site063Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed63s1)⟩

def g89 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g90 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (1,2), (3,2), (4,2), (5,6), (7,6), (8,6), (10,9), (11,9), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle8grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g90) 32 10 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g90) middle8grade 32 10 17 {15}
    [(12,15,false,0), (0,12,false,0), (13,12,false,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,true,0), (6,5,true,0), (10,9,false,0), (11,9,false,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (14,12,false,0), (16,15,true,0), (17,15,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g90) (edge g2) middle8grade {15} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g91 : Edges 17 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (8,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg91 : Universal (edge g91) 18 :=
  combine_pieces g91 g35 g34 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg35) (by exact @boundg34) (by decide) (by decide)

def g89p0 : Rule (edge g89) :=
  labelled_rule g89 g91 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg91) (by exact @boundg4) (by decide) (by decide)

def g92 : Edges 17 := [(1,0), (4,0), (5,4), (5,6), (5,7), (8,0), (8,9), (8,10), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g93 : Edges 15 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (6,7), (6,8), (9,0), (9,10), (9,11), (12,9), (13,12), (14,12)]

noncomputable def middle9grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g93) 26 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g93) middle9grade 26 12 15 {9}
    [(0,9,true,0), (12,9,false,0), (1,0,false,0), (2,0,false,0), (6,0,false,0), (13,12,false,0), (14,12,false,0), (3,2,false,0), (7,6,true,0), (8,6,true,0), (4,3,true,0), (5,3,true,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g93) (edge g2) middle9grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g94 : Edges 14 := [(2,1), (2,3), (2,4), (5,6), (5,7), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g95 : Edges 10 := [(1,2), (1,3), (4,5), (4,6), (7,4), (8,7), (9,7)]

theorem boundg95 : Universal (edge g95) 10 :=
  combine_pieces g95 g37 g88 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg37) (by exact @boundg88) (by decide) (by decide)

theorem boundg94 : Universal (edge g94) 14 :=
  combine_pieces g94 g35 g95 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 10 (by exact @boundg35) (by exact @boundg95) (by decide) (by decide)

def g93p0 : Rule (edge g93) :=
  labelled_rule g93 g94 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg94) (by exact @boundg4) (by decide) (by decide)

def g96 : Edges 14 := [(1,0), (2,0), (3,2), (3,4), (3,5), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g97 : Edges 12 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g98 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (3,5)]

def g99 : Edges 6 := [(1,0), (2,0), (3,2), (3,4), (3,5)]

def g100 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg100 : Universal (edge g100) 5 :=
  PortSmall.certified g100 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 2, 4]).get, ([2, 1, 4, 3, 0]).get, ([2, 4, 1, 0, 3]).get, ([1, 0, 4, 2, 3]).get, ([3, 0, 2, 1, 4]).get, ([0, 2, 3, 1, 4]).get, ([2, 1, 0, 3, 4]).get] (by decide) (by decide) (by decide)

def g99p4 : Rule (edge g99) :=
  labelled_rule g99 g100 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg100) (by exact @boundg4) (by decide) (by decide)

def g99p2 : Rule (edge g99) :=
  labelled_rule g99 g14 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 2 (by exact @boundg14) (by exact @boundg65) (by decide) (by decide)

theorem boundg99 : Universal (edge g99) 8 :=
  by_window ([g99p4, g99p2] : List (Rule (edge g99))).get 8 4 0 (by decide) (by decide)

theorem boundg98 : Universal (edge g98) 8 :=
  combine_pieces g98 g99 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg99) (by exact @boundg18) (by decide) (by decide)

def g97p6 : Rule (edge g97) :=
  labelled_rule g97 g9 g98 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg9) (by exact @boundg98) (by decide) (by decide)

def g101 : Edges 11 := [(1,0), (2,0), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g102 : Edges 9 := [(1,0), (2,0), (3,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g103 : Edges 8 := [(2,3), (2,4), (5,2), (6,5), (7,5)]

theorem boundg103 : Universal (edge g103) 8 :=
  combine_pieces g103 g37 g18 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg37) (by exact @boundg18) (by decide) (by decide)

def g102p0 : Rule (edge g102) :=
  labelled_rule g102 g103 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg103) (by exact @boundg4) (by decide) (by decide)

def g104 : Edges 5 := [(1,0), (2,0)]

theorem boundg104 : Universal (edge g104) 5 :=
  LeafCertificates.relabel g104 PendantCases.g701 ([0, 3, 4, 1, 2]).get true (by decide) (by decide) (by exact @PendantCases.boundg701) (by decide)

def g102p3 : Rule (edge g102) :=
  labelled_rule g102 g9 g104 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg9) (by exact @boundg104) (by decide) (by decide)

theorem boundg102 : Universal (edge g102) 13 :=
  by_window ([g102p0, g102p3] : List (Rule (edge g102))).get 13 4 0 (by decide) (by decide)

theorem boundg101 : Universal (edge g101) 13 :=
  combine_pieces g101 g102 g18 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 2 (by exact @boundg102) (by exact @boundg18) (by decide) (by decide)

def g97p3 : Rule (edge g97) :=
  labelled_rule g97 g4 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg101) (by decide) (by decide)

theorem boundg97 : Universal (edge g97) 17 :=
  by_window ([g97p6, g97p3] : List (Rule (edge g97))).get 17 0 8 (by decide) (by decide)

theorem boundg96 : Universal (edge g96) 17 :=
  combine_pieces g96 g97 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 2 (by exact @boundg97) (by exact @boundg18) (by decide) (by decide)

def g93p6 : Rule (edge g93) :=
  labelled_rule g93 g4 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg4) (by exact @boundg96) (by decide) (by decide)

def g93p2 : Rule (edge g93) :=
  labelled_rule g93 g14 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @boundg14) (by exact @boundg41) (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 26 :=
  ScoreSeed.by_scores ([g93p0, g93p6, g93p2] : List (Rule (edge g93))).get 26 12 15 (by decide) middle9

theorem boundg92 : Universal (edge g92) 26 :=
  combine_pieces g92 g93 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 2 (by exact @boundg93) (by exact @boundg18) (by decide) (by decide)

def g89p2 : Rule (edge g89) :=
  labelled_rule g89 g4 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg4) (by exact @boundg92) (by decide) (by decide)

def g105 : Edges 14 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11)]

def g106 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11)]

def g107 : Edges 8 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7)]

theorem boundg107 : Universal (edge g107) 10 :=
  LeafCertificates.relabel g107 g30 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg30) (by decide)

noncomputable def a4roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 8 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g106) :=
  PortOrder.labelled g106 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g4 g18 g107 g4) (PortOrder.four_bounds g4 g18 g107 g4 (by exact @boundg4) (by exact @boundg18) (by exact @boundg107) (by exact @boundg4))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g106.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g18 g107 g4) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg106 : Universal (edge g106) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g106))).get ([a4] : List (PortOrder.Rule (edge g106))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 22 :=
  combine_pieces g105 g106 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    22 2 (by exact @boundg106) (by exact @boundg18) (by decide) (by decide)

def g89p12 : Rule (edge g89) :=
  labelled_rule g89 g9 g105 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 22 (by exact @boundg9) (by exact @boundg105) (by decide) (by decide)

theorem proofr64s0 : Universal (edge g89) 32 :=
  ScoreSeed.by_scores ([g89p0, g89p2, g89p12] : List (Rule (edge g89))).get 32 14 21 (by decide) (PortOrder.turn_middle (D:=edge g89) (E:=edge g90) (by decide) middle8 (by decide))

theorem fixed64s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g73) 0 2 false) 32 :=
  SingleCatalog.placed _ g89 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr64s0) (by decide)

def cell64s0 : ShortWindow.Cell := ⟨64,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g72) 9 true (edge ForkSavingsGroup3.g73) 0
    ForkSavingsGroup3.site064Labels ForkSavingsGroup3.site064Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed64s0)⟩

def g108 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g109 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (1,2), (3,2), (4,2), (5,6), (7,6), (8,6), (9,10), (9,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle10grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g109) 32 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g109) middle10grade 32 11 17 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,true,0), (15,12,true,0), (13,12,false,0), (3,2,false,0), (4,2,false,0), (16,15,true,0), (17,15,true,0), (7,6,false,0), (8,6,false,0), (14,12,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g109) (edge g2) middle10grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g110 : Edges 17 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,8), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g111 : Edges 13 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g112 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg112 : Universal (edge g112) 10 :=
  LeafCertificates.relabel g112 g36 ([0, 1, 2, 6, 7, 8, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg36) (by decide)

theorem boundg111 : Universal (edge g111) 14 :=
  combine_pieces g111 g35 g112 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg35) (by exact @boundg112) (by decide) (by decide)

theorem boundg110 : Universal (edge g110) 18 :=
  combine_pieces g110 g35 g111 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg35) (by exact @boundg111) (by decide) (by decide)

def g108p0 : Rule (edge g108) :=
  labelled_rule g108 g110 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg110) (by exact @boundg4) (by decide) (by decide)

def g113 : Edges 17 := [(1,0), (4,0), (5,4), (5,6), (5,7), (8,0), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g114 : Edges 15 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,0), (9,10), (9,11), (12,9), (13,12), (14,12)]

def g115 : Edges 11 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6)]

def g116 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6)]

def g117 : Edges 8 := [(1,0), (2,0), (5,0), (6,5), (7,5)]

def g118 : Edges 6 := [(1,0), (2,0), (3,0), (4,3), (5,3)]

theorem boundg118 : Universal (edge g118) 8 :=
  LeafCertificates.relabel g118 g8 ([3, 4, 5, 0, 1, 2]).get true (by decide) (by decide) (by exact @boundg8) (by decide)

theorem boundg117 : Universal (edge g117) 8 :=
  combine_pieces g117 g118 g18 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg118) (by exact @boundg18) (by decide) (by decide)

def g116p3 : Rule (edge g116) :=
  labelled_rule g116 g4 g117 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg117) (by decide) (by decide)

def g116p2 : Rule (edge g116) :=
  labelled_rule g116 g14 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @boundg14) (by exact @boundg24) (by decide) (by decide)

theorem boundg116 : Universal (edge g116) 12 :=
  by_window ([g116p3, g116p2] : List (Rule (edge g116))).get 12 0 5 (by decide) (by decide)

theorem boundg115 : Universal (edge g115) 12 :=
  combine_pieces g115 g116 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    12 2 (by exact @boundg116) (by exact @boundg18) (by decide) (by decide)

def g114p9 : Rule (edge g114) :=
  labelled_rule g114 g9 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg9) (by exact @boundg115) (by decide) (by decide)

def g119 : Edges 14 := [(1,0), (2,0), (5,0), (6,5), (7,5), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g120 : Edges 12 := [(1,0), (2,0), (3,0), (4,3), (5,3), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g121 : Edges 8 := [(1,0), (2,0), (3,0), (4,3), (5,3)]

theorem boundg121 : Universal (edge g121) 8 :=
  LeafCertificates.relabel g121 g117 ([0, 1, 2, 5, 6, 7, 3, 4]).get false (by decide) (by decide) (by exact @boundg117) (by decide)

def g120p6 : Rule (edge g120) :=
  labelled_rule g120 g9 g121 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg9) (by exact @boundg121) (by decide) (by decide)

def g120p1 : Rule (edge g120) :=
  labelled_rule g120 g4 g60 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg4) (by exact @boundg60) (by decide) (by decide)

def g120p3 : Rule (edge g120) :=
  labelled_rule g120 g18 g102 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 13 (by exact @boundg18) (by exact @boundg102) (by decide) (by decide)

theorem boundg120 : Universal (edge g120) 18 :=
  by_window ([g120p6, g120p1, g120p3] : List (Rule (edge g120))).get 18 0 8 (by decide) (by decide)

theorem boundg119 : Universal (edge g119) 18 :=
  combine_pieces g119 g120 g18 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @boundg120) (by exact @boundg18) (by decide) (by decide)

def g114p3 : Rule (edge g114) :=
  labelled_rule g114 g4 g119 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @boundg4) (by exact @boundg119) (by decide) (by decide)

theorem boundg114 : Universal (edge g114) 24 :=
  by_window ([g114p9, g114p3] : List (Rule (edge g114))).get 24 0 12 (by decide) (by decide)

theorem boundg113 : Universal (edge g113) 24 :=
  combine_pieces g113 g114 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 2 (by exact @boundg114) (by exact @boundg18) (by decide) (by decide)

def g108p2 : Rule (edge g108) :=
  labelled_rule g108 g4 g113 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg113) (by decide) (by decide)

def g122 : Edges 14 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9)]

def g123 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9)]

noncomputable def middle11grade : Fin 12 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g123) 21 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g123) middle11grade 21 9 10 {0}
    [(1,0,false,0), (5,0,false,0), (9,0,false,0), (2,1,false,0), (6,5,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,6,true,0), (10,9,false,0), (11,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g123) (edge g2) middle11grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g124 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,8)]

theorem boundg124 : Universal (edge g124) 12 :=
  combine_pieces g124 g35 g74 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg35) (by exact @boundg74) (by decide) (by decide)

def g123p0 : Rule (edge g123) :=
  labelled_rule g123 g124 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg124) (by exact @boundg4) (by decide) (by decide)

def g125 : Edges 11 := [(1,0), (4,0), (5,4), (5,6), (5,7), (8,0), (9,8), (10,8)]

theorem boundg125 : Universal (edge g125) 12 :=
  LeafCertificates.relabel g125 g115 ([0, 1, 9, 10, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg115) (by decide)

def g123p2 : Rule (edge g123) :=
  labelled_rule g123 g4 g125 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg125) (by decide) (by decide)

def g123p1 : Rule (edge g123) :=
  labelled_rule g123 g14 g58 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 11 (by exact @boundg14) (by exact @boundg58) (by decide) (by decide)

theorem boundg123 : Universal (edge g123) 21 :=
  ScoreSeed.by_scores ([g123p0, g123p2, g123p1] : List (Rule (edge g123))).get 21 9 10 (by decide) middle11

theorem boundg122 : Universal (edge g122) 21 :=
  combine_pieces g122 g123 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    21 2 (by exact @boundg123) (by exact @boundg18) (by decide) (by decide)

def g108p12 : Rule (edge g108) :=
  labelled_rule g108 g9 g122 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg9) (by exact @boundg122) (by decide) (by decide)

theorem proofr65s0 : Universal (edge g108) 32 :=
  ScoreSeed.by_scores ([g108p0, g108p2, g108p12] : List (Rule (edge g108))).get 32 14 20 (by decide) (PortOrder.turn_middle (D:=edge g108) (E:=edge g109) (by decide) middle10 (by decide))

theorem fixed65s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g77) 0 2 false) 32 :=
  SingleCatalog.placed _ g108 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr65s0) (by decide)

def cell65s0 : ShortWindow.Cell := ⟨65,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g76) 9 true (edge ForkSavingsGroup3.g77) 0
    ForkSavingsGroup3.site065Labels ForkSavingsGroup3.site065Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed65s0)⟩

def g126 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g127 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (1,2), (3,2), (4,2), (5,6), (7,6), (8,6), (9,10), (9,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

noncomputable def middle12grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g127) 32 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g127) middle12grade 32 11 17 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,true,0), (15,12,true,0), (13,12,false,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g127) (edge g2) middle12grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g128 : Edges 17 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,8), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg128 : Universal (edge g128) 18 :=
  combine_pieces g128 g35 g79 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg35) (by exact @boundg79) (by decide) (by decide)

def g126p0 : Rule (edge g126) :=
  labelled_rule g126 g128 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg128) (by exact @boundg4) (by decide) (by decide)

def g129 : Edges 17 := [(1,0), (4,0), (5,4), (5,6), (5,7), (8,0), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g130 : Edges 15 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,0), (9,10), (9,11), (12,9), (12,13), (12,14)]

def g130p9 : Rule (edge g130) :=
  labelled_rule g130 g14 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg14) (by exact @boundg115) (by decide) (by decide)

def g131 : Edges 14 := [(1,0), (2,0), (5,0), (6,5), (7,5), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g132 : Edges 12 := [(1,0), (2,0), (3,0), (4,3), (5,3), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g132p6 : Rule (edge g132) :=
  labelled_rule g132 g14 g121 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg14) (by exact @boundg121) (by decide) (by decide)

def g133 : Edges 11 := [(1,0), (2,0), (3,0), (4,3), (5,3), (6,0), (6,7), (6,8)]

def g134 : Edges 9 := [(1,0), (2,0), (3,0), (4,3), (5,3), (6,0), (6,7), (6,8)]

def g135 : Edges 9 := [(0,1), (0,2), (0,3), (0,6), (3,4), (3,5), (7,6), (8,6)]

noncomputable def middle13grade : Fin 9 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g135) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g135) middle13grade 14 6 7 {3}
    [(0,3,false,0), (1,0,true,0), (2,0,true,0), (6,0,true,0), (7,6,false,0), (8,6,false,0), (4,3,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g135) (edge g2) middle13grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g136 : Edges 8 := [(3,2), (4,2), (5,6), (5,7)]

def g137 : Edges 5 := [(2,3), (2,4)]

theorem boundg137 : Universal (edge g137) 5 :=
  LeafCertificates.relabel g137 g104 ([3, 4, 0, 1, 2]).get true (by decide) (by decide) (by exact @boundg104) (by decide)

theorem boundg136 : Universal (edge g136) 8 :=
  combine_pieces g136 g9 g137 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inr 2, .inr 3, .inr 4]).get
    4 5 (by exact @boundg9) (by exact @boundg137) (by decide) (by decide)

def g134p0 : Rule (edge g134) :=
  labelled_rule g134 g136 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg136) (by exact @boundg4) (by decide) (by decide)

def g134p6 : Rule (edge g134) :=
  labelled_rule g134 g4 g121 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg121) (by decide) (by decide)

theorem boundg134 : Universal (edge g134) 14 :=
  ScoreSeed.by_scores ([g134p0, g134p6] : List (Rule (edge g134))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge g134) (E:=edge g135) (by decide) middle13 (by decide))

theorem boundg133 : Universal (edge g133) 14 :=
  combine_pieces g133 g134 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    14 2 (by exact @boundg134) (by exact @boundg18) (by decide) (by decide)

def g132p9 : Rule (edge g132) :=
  labelled_rule g132 g4 g133 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg4) (by exact @boundg133) (by decide) (by decide)

def g138 : Edges 9 := [(1,0), (2,0), (3,0), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g139 : Edges 8 := [(2,3), (2,4), (5,2), (5,6), (5,7)]

theorem boundg139 : Universal (edge g139) 8 :=
  LeafCertificates.relabel g139 g121 ([6, 7, 3, 4, 5, 0, 1, 2]).get true (by decide) (by decide) (by exact @boundg121) (by decide)

def g138p0 : Rule (edge g138) :=
  labelled_rule g138 g139 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg139) (by exact @boundg4) (by decide) (by decide)

def g138p3 : Rule (edge g138) :=
  labelled_rule g138 g14 g104 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg14) (by exact @boundg104) (by decide) (by decide)

theorem boundg138 : Universal (edge g138) 13 :=
  by_window ([g138p0, g138p3] : List (Rule (edge g138))).get 13 4 0 (by decide) (by decide)

def g132p3 : Rule (edge g132) :=
  labelled_rule g132 g18 g138 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 13 (by exact @boundg18) (by exact @boundg138) (by decide) (by decide)

theorem boundg132 : Universal (edge g132) 17 :=
  by_window ([g132p6, g132p9, g132p3] : List (Rule (edge g132))).get 17 0 8 (by decide) (by decide)

theorem boundg131 : Universal (edge g131) 17 :=
  combine_pieces g131 g132 g18 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 2 (by exact @boundg132) (by exact @boundg18) (by decide) (by decide)

def g130p3 : Rule (edge g130) :=
  labelled_rule g130 g4 g131 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg4) (by exact @boundg131) (by decide) (by decide)

theorem boundg130 : Universal (edge g130) 24 :=
  by_window ([g130p9, g130p3] : List (Rule (edge g130))).get 24 0 12 (by decide) (by decide)

theorem boundg129 : Universal (edge g129) 24 :=
  combine_pieces g129 g130 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 2 (by exact @boundg130) (by exact @boundg18) (by decide) (by decide)

def g126p2 : Rule (edge g126) :=
  labelled_rule g126 g4 g129 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg129) (by decide) (by decide)

def g126p12 : Rule (edge g126) :=
  labelled_rule g126 g14 g122 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg14) (by exact @boundg122) (by decide) (by decide)

theorem proofr65s1 : Universal (edge g126) 32 :=
  ScoreSeed.by_scores ([g126p0, g126p2, g126p12] : List (Rule (edge g126))).get 32 14 20 (by decide) (PortOrder.turn_middle (D:=edge g126) (E:=edge g127) (by decide) middle12 (by decide))

theorem fixed65s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g77) 0 2 true) 32 :=
  SingleCatalog.placed _ g126 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr65s1) (by decide)

def cell65s1 : ShortWindow.Cell := ⟨65,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g76) 9 true (edge ForkSavingsGroup3.g77) 0
    ForkSavingsGroup3.site065Labels ForkSavingsGroup3.site065Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed65s1)⟩

def g140 : Edges 18 := [(0,1), (0,8), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg140at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem targetg140at32mid : PortOrder.Middle (edge g140) 32 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g140) targetg140at32grade 32 13 17 {12}
    [(7,12,true,0), (15,12,false,0), (1,7,true,0), (16,15,false,0), (0,1,false,0), (2,1,false,0), (8,0,true,0), (3,2,false,0), (9,8,false,0), (4,3,false,0), (10,9,true,0), (5,4,true,0), (6,4,true,0), (11,10,false,0), (17,15,false,0), (13,12,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g140) (edge g2) targetg140at32grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g141 : Edges 17 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (8,7), (8,9), (10,9), (11,6), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g142 : Edges 13 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g143 : Edges 4 := [(1,0), (1,2), (3,2)]

def g144 : Edges 12 := [(1,0), (2,1), (5,0), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g145 : Edges 10 := [(1,0), (2,1), (3,0), (4,3), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g146 : Edges 6 := [(1,0), (2,1), (3,0)]

theorem boundg146 : Universal (edge g146) 6 :=
  LeafCertificates.relabel g146 PortBatch.g111 ([0, 2, 5, 1, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg111) (by decide)

def g145p4 : Rule (edge g145) :=
  labelled_rule g145 g9 g146 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg9) (by exact @boundg146) (by decide) (by decide)

def g147 : Edges 7 := [(1,0), (2,1), (3,0), (4,3), (4,5), (4,6)]

def g148 : Edges 6 := [(1,0), (3,2), (3,4), (3,5)]

theorem boundg148 : Universal (edge g148) 6 :=
  LeafCertificates.relabel g148 PortPilot.g39 ([0, 5, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

def g147p0 : Rule (edge g147) :=
  labelled_rule g147 g148 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg148) (by exact @boundg4) (by decide) (by decide)

def g149 : Edges 3 := [(1,0), (2,1)]

theorem boundg149 : Universal (edge g149) 3 :=
  LeafCertificates.relabel g149 PortPilot.g22 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g147p3 : Rule (edge g147) :=
  labelled_rule g147 g14 g149 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg14) (by exact @boundg149) (by decide) (by decide)

theorem boundg147 : Universal (edge g147) 9 :=
  by_window ([g147p0, g147p3] : List (Rule (edge g147))).get 9 4 0 (by decide) (by decide)

def g145p7 : Rule (edge g145) :=
  labelled_rule g145 g18 g147 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 9 (by exact @boundg18) (by exact @boundg147) (by decide) (by decide)

def g150 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,2), (6,5), (7,5)]

def g150p2 : Rule (edge g150) :=
  labelled_rule g150 g9 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg9) (by exact @boundg44) (by decide) (by decide)

def g151 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg151 : Universal (edge g151) 7 :=
  LeafCertificates.relabel g151 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def g150p5 : Rule (edge g150) :=
  labelled_rule g150 g18 g151 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 7 (by exact @boundg18) (by exact @boundg151) (by decide) (by decide)

theorem boundg150 : Universal (edge g150) 11 :=
  by_window ([g150p2, g150p5] : List (Rule (edge g150))).get 11 2 4 (by decide) (by decide)

def g145p1 : Rule (edge g145) :=
  labelled_rule g145 g2 g150 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 11 (by exact @boundg2) (by exact @boundg150) (by decide) (by decide)

theorem boundg145 : Universal (edge g145) 13 :=
  by_window ([g145p4, g145p7, g145p1] : List (Rule (edge g145))).get 13 1 6 (by decide) (by decide)

theorem boundg144 : Universal (edge g144) 13 :=
  combine_pieces g144 g145 g18 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg145) (by exact @boundg18) (by decide) (by decide)

def g142p3 : Rule (edge g142) :=
  labelled_rule g142 g4 g144 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg4) (by exact @boundg144) (by decide) (by decide)

def g152 : Edges 9 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0)]

def g153 : Edges 7 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0)]

def g154 : Edges 6 := [(1,0), (2,1), (5,0)]

theorem boundg154 : Universal (edge g154) 6 :=
  LeafCertificates.relabel g154 g146 ([0, 1, 2, 4, 5, 3]).get false (by decide) (by decide) (by exact @boundg146) (by decide)

def g153p3 : Rule (edge g153) :=
  labelled_rule g153 g4 g154 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg154) (by decide) (by decide)

def g153p2 : Rule (edge g153) :=
  labelled_rule g153 g14 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2)]).get
    4 4 (by exact @boundg14) (by exact @boundg9) (by decide) (by decide)

theorem boundg153 : Universal (edge g153) 10 :=
  by_window ([g153p3, g153p2] : List (Rule (edge g153))).get 10 0 4 (by decide) (by decide)

theorem boundg152 : Universal (edge g152) 10 :=
  combine_pieces g152 g153 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg153) (by exact @boundg18) (by decide) (by decide)

def g142p7 : Rule (edge g142) :=
  labelled_rule g142 g9 g152 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg9) (by exact @boundg152) (by decide) (by decide)

def g155 : Edges 6 := [(1,0), (2,1), (3,2), (3,4), (3,5)]

def g156 : Edges 5 := [(1,0), (2,1), (3,2), (3,4)]

theorem boundg156 : Universal (edge g156) 5 :=
  PortSmall.certified g156 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([2, 1, 0, 3, 4]).get, ([2, 4, 3, 0, 1]).get, ([4, 2, 1, 0, 3]).get] (by decide) (by decide) (by decide)

def g155p4 : Rule (edge g155) :=
  labelled_rule g155 g156 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg156) (by exact @boundg4) (by decide) (by decide)

def g155p2 : Rule (edge g155) :=
  labelled_rule g155 g14 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 2 (by exact @boundg14) (by exact @boundg65) (by decide) (by decide)

theorem boundg155 : Universal (edge g155) 8 :=
  by_window ([g155p4, g155p2] : List (Rule (edge g155))).get 8 4 0 (by decide) (by decide)

def g142p6 : Rule (edge g142) :=
  labelled_rule g142 g37 g155 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 8 (by exact @boundg37) (by exact @boundg155) (by decide) (by decide)

theorem boundg142 : Universal (edge g142) 18 :=
  by_window ([g142p3, g142p7, g142p6] : List (Rule (edge g142))).get 18 0 8 (by decide) (by decide)

theorem boundg143 : Universal (edge g143) 4 :=
  LeafCertificates.relabel g143 PortBatch.g8 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem boundg141 : Universal (edge g141) 18 :=
  combine_pieces g141 g142 g143 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 4 (by exact @boundg142) (by exact @boundg143) (by decide) (by decide)

def g140p0 : Rule (edge g140) :=
  labelled_rule g140 g4 g141 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @boundg4) (by exact @boundg141) (by decide) (by decide)

def g157 : Edges 17 := [(0,7), (2,1), (3,2), (3,4), (3,5), (8,7), (8,9), (10,9), (11,6), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g158 : Edges 5 := [(0,1), (2,1), (2,3), (4,3)]

def g159 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg158 : Universal (edge g158) 8 :=
  LeafCertificates.relabel g158 PortBatch.g603 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg603) (by decide)

theorem boundg159 : Universal (edge g159) 14 :=
  combine_pieces g159 g63 g151 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 7 (by exact @boundg63) (by exact @boundg151) (by decide) (by decide)

theorem boundg157 : Universal (edge g157) 19 :=
  combine_pieces g157 g158 g159 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 14 (by exact @boundg158) (by exact @boundg159) (by decide) (by decide)

def g140p1 : Rule (edge g140) :=
  labelled_rule g140 g157 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg157) (by exact @boundg4) (by decide) (by decide)

theorem targetg140at32 : Universal (edge g140) 32 :=
  ScoreSeed.by_scores ([g140p0, g140p1] : List (Rule (edge g140))).get 32 13 17 (by decide) targetg140at32mid

theorem fixed68s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g96) 7 2 false) 32 :=
  SingleCatalog.placed _ g140 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg140at32) (by decide)

def cell68s0 : ShortWindow.Cell := ⟨68,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g95) 8 true (edge ForkSavingsGroup3.g96) 7
    ForkSavingsGroup3.site068Labels ForkSavingsGroup3.site068Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed68s0)⟩

def g160 : Edges 18 := [(0,1), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g161 : Edges 11 := [(0,1), (2,1), (2,3), (3,4), (5,4), (6,4), (7,0), (7,8), (9,8), (9,10)]

def g162 : Edges 10 := [(0,1), (2,1), (2,3), (3,4), (5,4), (6,4), (8,7), (8,9)]

def g163 : Edges 7 := [(0,1), (2,1), (2,3), (3,4), (5,4), (6,4)]

def g164 : Edges 3 := [(1,0), (1,2)]

def g165 : Edges 6 := [(0,1), (2,3), (4,3), (5,3)]

theorem boundg165 : Universal (edge g165) 6 :=
  LeafCertificates.relabel g165 g148 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg148) (by decide)

def g163p2 : Rule (edge g163) :=
  labelled_rule g163 g4 g165 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg165) (by decide) (by decide)

def g166 : Edges 3 := [(0,1), (2,1)]

theorem boundg166 : Universal (edge g166) 4 :=
  LeafCertificates.relabel g166 g14 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg14) (by decide)

def g163p3 : Rule (edge g163) :=
  labelled_rule g163 g166 g9 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    4 4 (by exact @boundg166) (by exact @boundg9) (by decide) (by decide)

theorem boundg163 : Universal (edge g163) 10 :=
  by_window ([g163p2, g163p3] : List (Rule (edge g163))).get 10 0 4 (by decide) (by decide)

theorem boundg164 : Universal (edge g164) 4 :=
  LeafCertificates.relabel g164 g166 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg166) (by decide)

theorem boundg162 : Universal (edge g162) 11 :=
  combine_pieces g162 g163 g164 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    10 4 (by exact @boundg163) (by exact @boundg164) (by decide) (by decide)

def g161p7 : Rule (edge g161) :=
  labelled_rule g161 g4 g162 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg4) (by exact @boundg162) (by decide) (by decide)

def g167 : Edges 4 := [(0,1), (2,1), (2,3)]

def g168 : Edges 6 := [(1,0), (1,2), (2,3), (4,3), (5,3)]

theorem boundg167 : Universal (edge g167) 4 :=
  LeafCertificates.relabel g167 g143 ([3, 2, 1, 0]).get false (by decide) (by decide) (by exact @boundg143) (by decide)

theorem boundg168 : Universal (edge g168) 8 :=
  LeafCertificates.relabel g168 g99 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg99) (by decide)

def g161p0 : Rule (edge g161) :=
  labelled_rule g161 g167 g168 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @boundg167) (by exact @boundg168) (by decide) (by decide)

theorem boundg161 : Universal (edge g161) 16 :=
  by_window ([g161p7, g161p0] : List (Rule (edge g161))).get 16 0 8 (by decide) (by decide)

def g160p7 : Rule (edge g160) :=
  labelled_rule g160 g37 g161 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 16 (by exact @boundg37) (by exact @boundg161) (by decide) (by decide)

def g169 : Edges 12 := [(2,0), (2,3), (4,3), (4,5), (6,1), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g170 : Edges 5 := [(1,0), (1,2), (3,2), (3,4)]

theorem boundg170 : Universal (edge g170) 8 :=
  LeafCertificates.relabel g170 g158 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg158) (by decide)

theorem boundg169 : Universal (edge g169) 15 :=
  combine_pieces g169 g170 g63 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg170) (by exact @boundg63) (by decide) (by decide)

noncomputable def a5roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g160) :=
  PortOrder.labelled g160 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests g4 g5 g169 g4) (PortOrder.four_bounds g4 g5 g169 g4 (by exact @boundg4) (by exact @boundg5) (by exact @boundg169) (by exact @boundg4))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g160.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g5 g169 g4) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg160at32 : Universal (edge g160) 32 :=
  PortOrder.by_crossing ([g160p7] : List (Rule (edge g160))).get ([a5] : List (PortOrder.Rule (edge g160))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed69s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g100) 7 2 false) 32 :=
  SingleCatalog.placed _ g160 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg160at32) (by decide)

def cell69s0 : ShortWindow.Cell := ⟨69,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g99) 8 true (edge ForkSavingsGroup3.g100) 7
    ForkSavingsGroup3.site069Labels ForkSavingsGroup3.site069Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed69s0)⟩

def g171 : Edges 18 := [(0,1), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g171p7 : Rule (edge g171) :=
  labelled_rule g171 g8 g161 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 16 (by exact @boundg8) (by exact @boundg161) (by decide) (by decide)

def g172 : Edges 12 := [(2,0), (2,3), (4,3), (4,5), (6,1), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg172 : Universal (edge g172) 15 :=
  combine_pieces g172 g170 g19 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg170) (by exact @boundg19) (by decide) (by decide)

noncomputable def a6roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g171) :=
  PortOrder.labelled g171 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests g4 g5 g172 g4) (PortOrder.four_bounds g4 g5 g172 g4 (by exact @boundg4) (by exact @boundg5) (by exact @boundg172) (by exact @boundg4))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g171.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g5 g172 g4) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg171at32 : Universal (edge g171) 32 :=
  PortOrder.by_crossing ([g171p7] : List (Rule (edge g171))).get ([a6] : List (PortOrder.Rule (edge g171))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed69s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g100) 7 2 true) 32 :=
  SingleCatalog.placed _ g171 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg171at32) (by decide)

def cell69s1 : ShortWindow.Cell := ⟨69,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g99) 8 true (edge ForkSavingsGroup3.g100) 7
    ForkSavingsGroup3.site069Labels ForkSavingsGroup3.site069Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed69s1)⟩

def g173 : Edges 18 := [(0,1), (2,1), (3,2), (3,4), (5,4), (6,4), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g174 : Edges 17 := [(0,1), (2,1), (4,3), (5,3), (6,1), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g175 : Edges 14 := [(0,1), (2,1), (3,1), (4,0), (4,5), (6,5), (6,7), (8,3), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g176 : Edges 13 := [(0,1), (2,1), (3,1), (5,4), (5,6), (7,3), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g177 : Edges 10 := [(0,1), (2,1), (3,1), (4,3), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g178 : Edges 6 := [(0,1), (2,1), (3,1)]

theorem boundg178 : Universal (edge g178) 6 :=
  LeafCertificates.relabel g178 PendantCases.g171 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg171) (by decide)

def g177p4 : Rule (edge g177) :=
  labelled_rule g177 g9 g178 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg9) (by exact @boundg178) (by decide) (by decide)

def g179 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g179p3 : Rule (edge g179) :=
  labelled_rule g179 g9 g104 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg9) (by exact @boundg104) (by decide) (by decide)

def g179p6 : Rule (edge g179) :=
  labelled_rule g179 g18 g99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg18) (by exact @boundg99) (by decide) (by decide)

def g180 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,3), (7,6)]

def g180p3 : Rule (edge g180) :=
  labelled_rule g180 g65 g104 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg65) (by exact @boundg104) (by decide) (by decide)

def g181 : Edges 7 := [(1,0), (2,1), (2,3), (2,4), (5,2), (6,5)]

def g181p2 : Rule (edge g181) :=
  labelled_rule g181 g65 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg65) (by exact @boundg44) (by decide) (by decide)

def g181p5 : Rule (edge g181) :=
  labelled_rule g181 g2 g151 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0]).get
    1 7 (by exact @boundg2) (by exact @boundg151) (by decide) (by decide)

theorem boundg181 : Universal (edge g181) 9 :=
  by_window ([g181p2, g181p5] : List (Rule (edge g181))).get 9 1 4 (by decide) (by decide)

def g180p1 : Rule (edge g180) :=
  labelled_rule g180 g4 g181 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg4) (by exact @boundg181) (by decide) (by decide)

def g180p6 : Rule (edge g180) :=
  labelled_rule g180 g2 g99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0]).get
    1 8 (by exact @boundg2) (by exact @boundg99) (by decide) (by decide)

theorem boundg180 : Universal (edge g180) 10 :=
  by_window ([g180p3, g180p1, g180p6] : List (Rule (edge g180))).get 10 0 5 (by decide) (by decide)

def g179p7 : Rule (edge g179) :=
  labelled_rule g179 g4 g180 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg180) (by decide) (by decide)

theorem boundg179 : Universal (edge g179) 12 :=
  by_window ([g179p3, g179p6, g179p7] : List (Rule (edge g179))).get 12 0 5 (by decide) (by decide)

def g177p0 : Rule (edge g177) :=
  labelled_rule g177 g4 g179 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg179) (by decide) (by decide)

def g182 : Edges 7 := [(0,1), (2,1), (3,1), (4,3), (4,5), (4,6)]

def g182p4 : Rule (edge g182) :=
  labelled_rule g182 g4 g178 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg178) (by decide) (by decide)

def g182p3 : Rule (edge g182) :=
  labelled_rule g182 g14 g166 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg14) (by exact @boundg166) (by decide) (by decide)

theorem boundg182 : Universal (edge g182) 10 :=
  by_window ([g182p4, g182p3] : List (Rule (edge g182))).get 10 0 4 (by decide) (by decide)

def g177p7 : Rule (edge g177) :=
  labelled_rule g177 g18 g182 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg18) (by exact @boundg182) (by decide) (by decide)

theorem boundg177 : Universal (edge g177) 14 :=
  by_window ([g177p4, g177p0, g177p7] : List (Rule (edge g177))).get 14 0 6 (by decide) (by decide)

theorem boundg176 : Universal (edge g176) 14 :=
  combine_pieces g176 g177 g164 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg177) (by exact @boundg164) (by decide) (by decide)

def g175p4 : Rule (edge g175) :=
  labelled_rule g175 g4 g176 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg4) (by exact @boundg176) (by decide) (by decide)

def g183 : Edges 7 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6)]

def g183p0 : Rule (edge g183) :=
  labelled_rule g183 g167 g65 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg167) (by exact @boundg65) (by decide) (by decide)

def g184 : Edges 6 := [(0,1), (2,1), (3,0), (4,5)]

theorem boundg184 : Universal (edge g184) 6 :=
  LeafCertificates.relabel g184 PortPilot.g82 ([0, 1, 2, 3, 5, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg82) (by decide)

def g183p4 : Rule (edge g183) :=
  labelled_rule g183 g184 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    6 0 (by exact @boundg184) (by exact @boundg4) (by decide) (by decide)

theorem boundg183 : Universal (edge g183) 8 :=
  by_window ([g183p0, g183p4] : List (Rule (edge g183))).get 8 4 0 (by decide) (by decide)

def g175p3 : Rule (edge g175) :=
  labelled_rule g175 g37 g183 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 8 (by exact @boundg37) (by exact @boundg183) (by decide) (by decide)

def g185 : Edges 10 := [(0,1), (2,1), (3,1), (4,0), (4,5), (6,5), (6,7)]

def g186 : Edges 8 := [(0,1), (2,1), (3,1), (4,0), (4,5), (6,5), (6,7)]

def g187 : Edges 7 := [(0,1), (2,1), (3,1), (4,0), (5,6)]

theorem boundg187 : Universal (edge g187) 7 :=
  LeafCertificates.relabel g187 PortPilot.g86 ([0, 1, 2, 3, 4, 6, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg86) (by decide)

def g186p5 : Rule (edge g186) :=
  labelled_rule g186 g187 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6]).get
    7 0 (by exact @boundg187) (by exact @boundg4) (by decide) (by decide)

def g186p0 : Rule (edge g186) :=
  labelled_rule g186 g167 g9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @boundg167) (by exact @boundg9) (by decide) (by decide)

theorem boundg186 : Universal (edge g186) 11 :=
  by_window ([g186p5, g186p0] : List (Rule (edge g186))).get 11 4 0 (by decide) (by decide)

theorem boundg185 : Universal (edge g185) 11 :=
  combine_pieces g185 g186 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg186) (by exact @boundg18) (by decide) (by decide)

def g175p8 : Rule (edge g175) :=
  labelled_rule g175 g9 g185 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg9) (by exact @boundg185) (by decide) (by decide)

theorem boundg175 : Universal (edge g175) 19 :=
  by_window ([g175p4, g175p3, g175p8] : List (Rule (edge g175))).get 19 0 8 (by decide) (by decide)

theorem boundg174 : Universal (edge g174) 19 :=
  combine_pieces g174 g175 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    19 4 (by exact @boundg175) (by exact @boundg9) (by decide) (by decide)

def g173p3 : Rule (edge g173) :=
  labelled_rule g173 g4 g174 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg4) (by exact @boundg174) (by decide) (by decide)

def g188 : Edges 11 := [(0,1), (2,1), (3,2), (3,4), (5,4), (6,4), (7,0), (7,8), (9,8), (9,10)]

def g189 : Edges 10 := [(0,1), (2,1), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9)]

theorem boundg189 : Universal (edge g189) 11 :=
  combine_pieces g189 g183 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 4 (by exact @boundg183) (by exact @boundg9) (by decide) (by decide)

def g188p3 : Rule (edge g188) :=
  labelled_rule g188 g4 g189 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg4) (by exact @boundg189) (by decide) (by decide)

def g190 : Edges 6 := [(1,0), (2,1), (2,3), (4,3), (5,3)]

noncomputable def middle14grade : Fin 6 → ℕ := ([0, 0, 0, 4, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g190) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g190) middle14grade 9 4 4 {3}
    [(2,3,false,0), (4,3,false,0), (5,3,false,0), (1,2,true,0), (0,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g190) (edge g2) middle14grade {3} ([0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g191 : Edges 5 := [(1,0), (3,2), (4,2)]

theorem boundg191 : Universal (edge g191) 5 :=
  LeafCertificates.relabel g191 PortPilot.g35 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg35) (by decide)

def g190p2 : Rule (edge g190) :=
  labelled_rule g190 g4 g191 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg191) (by decide) (by decide)

def g190p3 : Rule (edge g190) :=
  labelled_rule g190 g67 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    5 0 (by exact @boundg67) (by exact @boundg4) (by decide) (by decide)

theorem boundg190 : Universal (edge g190) 9 :=
  ScoreSeed.by_scores ([g190p2, g190p3] : List (Rule (edge g190))).get 9 4 4 (by decide) middle14

def g188p0 : Rule (edge g188) :=
  labelled_rule g188 g167 g190 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 9 (by exact @boundg167) (by exact @boundg190) (by decide) (by decide)

def g192 : Edges 6 := [(0,1), (2,0), (2,3), (4,3), (4,5)]

def g192p0 : Rule (edge g192) :=
  labelled_rule g192 g167 g2 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 1 (by exact @boundg167) (by exact @boundg2) (by decide) (by decide)

def g193 : Edges 5 := [(0,1), (2,0), (3,4)]

theorem boundg193 : Universal (edge g193) 5 :=
  LeafCertificates.relabel g193 PortPilot.g21 ([1, 2, 3, 4, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg21) (by decide)

def g192p3 : Rule (edge g192) :=
  labelled_rule g192 g193 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    5 0 (by exact @boundg193) (by exact @boundg4) (by decide) (by decide)

theorem boundg192 : Universal (edge g192) 8 :=
  by_window ([g192p0, g192p3] : List (Rule (edge g192))).get 8 4 0 (by decide) (by decide)

def g188p2 : Rule (edge g188) :=
  labelled_rule g188 g5 g192 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 8 (by exact @boundg5) (by exact @boundg192) (by decide) (by decide)

theorem boundg188 : Universal (edge g188) 16 :=
  by_window ([g188p3, g188p0, g188p2] : List (Rule (edge g188))).get 16 0 8 (by decide) (by decide)

def g173p7 : Rule (edge g173) :=
  labelled_rule g173 g37 g188 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 16 (by exact @boundg37) (by exact @boundg188) (by decide) (by decide)

theorem targetg173at32 : Universal (edge g173) 32 :=
  by_window ([g173p3, g173p7] : List (Rule (edge g173))).get 32 0 16 (by decide) (by decide)

theorem fixed71s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g111) 7 2 false) 32 :=
  SingleCatalog.placed _ g173 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg173at32) (by decide)

def cell71s0 : ShortWindow.Cell := ⟨71,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g110) 8 true (edge ForkSavingsGroup3.g111) 7
    ForkSavingsGroup3.site071Labels ForkSavingsGroup3.site071Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed71s0)⟩

def g194 : Edges 18 := [(0,1), (2,1), (3,2), (3,4), (5,4), (6,4), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g195 : Edges 17 := [(0,1), (2,1), (4,3), (5,3), (6,1), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g196 : Edges 14 := [(0,1), (2,1), (3,1), (4,0), (4,5), (6,5), (6,7), (8,3), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g197 : Edges 13 := [(0,1), (2,1), (3,1), (5,4), (5,6), (7,3), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g198 : Edges 10 := [(0,1), (2,1), (3,1), (4,3), (4,5), (4,6), (7,4), (7,8), (7,9)]

def g198p4 : Rule (edge g198) :=
  labelled_rule g198 g14 g178 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg14) (by exact @boundg178) (by decide) (by decide)

def g199 : Edges 9 := [(0,1), (2,1), (3,1), (4,3), (4,5), (4,6)]

theorem boundg199 : Universal (edge g199) 10 :=
  combine_pieces g199 g182 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg182) (by exact @boundg18) (by decide) (by decide)

def g198p7 : Rule (edge g198) :=
  labelled_rule g198 g4 g199 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg199) (by decide) (by decide)

theorem boundg198 : Universal (edge g198) 14 :=
  by_window ([g198p4, g198p7] : List (Rule (edge g198))).get 14 0 6 (by decide) (by decide)

theorem boundg197 : Universal (edge g197) 14 :=
  combine_pieces g197 g198 g164 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg198) (by exact @boundg164) (by decide) (by decide)

def g196p4 : Rule (edge g196) :=
  labelled_rule g196 g4 g197 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg4) (by exact @boundg197) (by decide) (by decide)

def g196p3 : Rule (edge g196) :=
  labelled_rule g196 g8 g183 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 8 (by exact @boundg8) (by exact @boundg183) (by decide) (by decide)

def g196p8 : Rule (edge g196) :=
  labelled_rule g196 g14 g185 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg14) (by exact @boundg185) (by decide) (by decide)

theorem boundg196 : Universal (edge g196) 19 :=
  by_window ([g196p4, g196p3, g196p8] : List (Rule (edge g196))).get 19 0 8 (by decide) (by decide)

theorem boundg195 : Universal (edge g195) 19 :=
  combine_pieces g195 g196 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    19 4 (by exact @boundg196) (by exact @boundg9) (by decide) (by decide)

def g194p3 : Rule (edge g194) :=
  labelled_rule g194 g4 g195 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg4) (by exact @boundg195) (by decide) (by decide)

def g194p7 : Rule (edge g194) :=
  labelled_rule g194 g8 g188 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 16 (by exact @boundg8) (by exact @boundg188) (by decide) (by decide)

theorem targetg194at32 : Universal (edge g194) 32 :=
  by_window ([g194p3, g194p7] : List (Rule (edge g194))).get 32 0 16 (by decide) (by decide)

theorem fixed71s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g111) 7 2 true) 32 :=
  SingleCatalog.placed _ g194 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg194at32) (by decide)

def cell71s1 : ShortWindow.Cell := ⟨71,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g110) 8 true (edge ForkSavingsGroup3.g111) 7
    ForkSavingsGroup3.site071Labels ForkSavingsGroup3.site071Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed71s1)⟩

def g200 : Edges 18 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g201 : Edges 17 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,7), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g202 : Edges 14 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (8,7), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g203 : Edges 13 := [(0,1), (2,1), (3,2), (6,1), (7,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g204 : Edges 11 := [(0,1), (2,1), (3,2), (4,1), (5,4), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g205 : Edges 7 := [(0,1), (2,1), (3,2), (4,1)]

theorem boundg205 : Universal (edge g205) 7 :=
  LeafCertificates.relabel g205 PortBatch.g502 ([3, 0, 1, 2, 6, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg502) (by decide)

def g204p5 : Rule (edge g204) :=
  labelled_rule g204 g9 g205 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg9) (by exact @boundg205) (by decide) (by decide)

def g206 : Edges 4 := [(0,1), (2,1), (3,2)]

theorem boundg206 : Universal (edge g206) 4 :=
  LeafCertificates.relabel g206 PortPilot.g29 ([2, 1, 0, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g204p4 : Rule (edge g204) :=
  labelled_rule g204 g37 g206 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg37) (by exact @boundg206) (by decide) (by decide)

theorem boundg204 : Universal (edge g204) 15 :=
  by_window ([g204p5, g204p4] : List (Rule (edge g204))).get 15 4 4 (by decide) (by decide)

theorem boundg203 : Universal (edge g203) 15 :=
  combine_pieces g203 g204 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg204) (by exact @boundg18) (by decide) (by decide)

def g202p4 : Rule (edge g202) :=
  labelled_rule g202 g4 g203 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg4) (by exact @boundg203) (by decide) (by decide)

def g207 : Edges 10 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1)]

def g208 : Edges 8 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1)]

def g209 : Edges 7 := [(0,1), (2,1), (3,2), (6,1)]

theorem boundg209 : Universal (edge g209) 7 :=
  LeafCertificates.relabel g209 g205 ([0, 1, 2, 3, 5, 6, 4]).get false (by decide) (by decide) (by exact @boundg205) (by decide)

def g208p4 : Rule (edge g208) :=
  labelled_rule g208 g4 g209 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg209) (by decide) (by decide)

def g208p3 : Rule (edge g208) :=
  labelled_rule g208 g14 g5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3)]).get
    4 6 (by exact @boundg14) (by exact @boundg5) (by decide) (by decide)

theorem boundg208 : Universal (edge g208) 12 :=
  by_window ([g208p4, g208p3] : List (Rule (edge g208))).get 12 0 6 (by decide) (by decide)

theorem boundg207 : Universal (edge g207) 12 :=
  combine_pieces g207 g208 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @boundg208) (by exact @boundg18) (by decide) (by decide)

def g202p8 : Rule (edge g202) :=
  labelled_rule g202 g9 g207 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg9) (by exact @boundg207) (by decide) (by decide)

def g210 : Edges 7 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6)]

theorem boundg210 : Universal (edge g210) 10 :=
  LeafCertificates.relabel g210 g153 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg153) (by decide)

def g202p7 : Rule (edge g202) :=
  labelled_rule g202 g37 g210 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 10 (by exact @boundg37) (by exact @boundg210) (by decide) (by decide)

theorem boundg202 : Universal (edge g202) 20 :=
  by_window ([g202p4, g202p8, g202p7] : List (Rule (edge g202))).get 20 0 10 (by decide) (by decide)

theorem boundg201 : Universal (edge g201) 20 :=
  combine_pieces g201 g202 g164 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 4 (by exact @boundg202) (by exact @boundg164) (by decide) (by decide)

def g200p8 : Rule (edge g200) :=
  labelled_rule g200 g4 g201 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg201) (by decide) (by decide)

def g211 : Edges 11 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,0), (7,8), (9,8), (9,10)]

def g212 : Edges 10 := [(0,1), (2,1), (3,2), (6,0), (6,7), (8,7), (8,9)]

def g213 : Edges 8 := [(0,1), (2,1), (3,2), (4,0), (4,5), (6,5), (6,7)]

def g213p0 : Rule (edge g213) :=
  labelled_rule g213 g167 g149 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg167) (by exact @boundg149) (by decide) (by decide)

def g214 : Edges 7 := [(0,1), (2,1), (3,2), (4,0), (5,6)]

def g215 : Edges 5 := [(0,1), (2,1), (3,2), (4,0)]

def g216 : Edges 2 := [(0,1)]

theorem boundg215 : Universal (edge g215) 5 :=
  LeafCertificates.relabel g215 PortPilot.g27 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg27) (by decide)

theorem boundg216 : Universal (edge g216) 2 :=
  LeafCertificates.relabel g216 g65 ([1, 0]).get false (by decide) (by decide) (by exact @boundg65) (by decide)

theorem boundg214 : Universal (edge g214) 7 :=
  combine_pieces g214 g215 g216 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    5 2 (by exact @boundg215) (by exact @boundg216) (by decide) (by decide)

def g213p5 : Rule (edge g213) :=
  labelled_rule g213 g214 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6]).get
    7 0 (by exact @boundg214) (by exact @boundg4) (by decide) (by decide)

theorem boundg213 : Universal (edge g213) 10 :=
  by_window ([g213p0, g213p5] : List (Rule (edge g213))).get 10 4 0 (by decide) (by decide)

theorem boundg212 : Universal (edge g212) 10 :=
  combine_pieces g212 g213 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @boundg213) (by exact @boundg18) (by decide) (by decide)

def g211p4 : Rule (edge g211) :=
  labelled_rule g211 g4 g212 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg4) (by exact @boundg212) (by decide) (by decide)

def g211p0 : Rule (edge g211) :=
  labelled_rule g211 g167 g155 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @boundg167) (by exact @boundg155) (by decide) (by decide)

theorem boundg211 : Universal (edge g211) 16 :=
  by_window ([g211p4, g211p0] : List (Rule (edge g211))).get 16 0 8 (by decide) (by decide)

def g200p7 : Rule (edge g200) :=
  labelled_rule g200 g37 g211 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 16 (by exact @boundg37) (by exact @boundg211) (by decide) (by decide)

theorem targetg200at32 : Universal (edge g200) 32 :=
  by_window ([g200p8, g200p7] : List (Rule (edge g200))).get 32 0 16 (by decide) (by decide)

theorem fixed72s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g1) 7 2 false) 32 :=
  SingleCatalog.placed _ g200 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg200at32) (by decide)

def cell72s0 : ShortWindow.Cell := ⟨72,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g0) 8 true (edge ForkSavingsGroup4.g1) 7
    ForkSavingsGroup4.site072Labels ForkSavingsGroup4.site072Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed72s0)⟩

def g217 : Edges 18 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g218 : Edges 17 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,7), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g219 : Edges 14 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (8,7), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g220 : Edges 13 := [(0,1), (2,1), (3,2), (6,1), (7,6), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g221 : Edges 11 := [(0,1), (2,1), (3,2), (4,1), (5,4), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g221p5 : Rule (edge g221) :=
  labelled_rule g221 g14 g205 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg14) (by exact @boundg205) (by decide) (by decide)

def g222 : Edges 10 := [(0,1), (2,1), (3,2), (4,1), (5,4), (5,6), (5,7)]

def g223 : Edges 8 := [(0,1), (2,1), (3,2), (4,1), (5,4), (5,6), (5,7)]

def g223p5 : Rule (edge g223) :=
  labelled_rule g223 g4 g205 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg205) (by decide) (by decide)

def g223p4 : Rule (edge g223) :=
  labelled_rule g223 g14 g206 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg14) (by exact @boundg206) (by decide) (by decide)

theorem boundg223 : Universal (edge g223) 11 :=
  by_window ([g223p5, g223p4] : List (Rule (edge g223))).get 11 0 4 (by decide) (by decide)

theorem boundg222 : Universal (edge g222) 11 :=
  combine_pieces g222 g223 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg223) (by exact @boundg18) (by decide) (by decide)

def g221p8 : Rule (edge g221) :=
  labelled_rule g221 g4 g222 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg4) (by exact @boundg222) (by decide) (by decide)

theorem boundg221 : Universal (edge g221) 15 :=
  by_window ([g221p5, g221p8] : List (Rule (edge g221))).get 15 0 7 (by decide) (by decide)

theorem boundg220 : Universal (edge g220) 15 :=
  combine_pieces g220 g221 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg221) (by exact @boundg18) (by decide) (by decide)

def g219p4 : Rule (edge g219) :=
  labelled_rule g219 g4 g220 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg4) (by exact @boundg220) (by decide) (by decide)

def g219p8 : Rule (edge g219) :=
  labelled_rule g219 g14 g207 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg14) (by exact @boundg207) (by decide) (by decide)

def g219p7 : Rule (edge g219) :=
  labelled_rule g219 g8 g210 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 10 (by exact @boundg8) (by exact @boundg210) (by decide) (by decide)

theorem boundg219 : Universal (edge g219) 20 :=
  by_window ([g219p4, g219p8, g219p7] : List (Rule (edge g219))).get 20 0 10 (by decide) (by decide)

theorem boundg218 : Universal (edge g218) 20 :=
  combine_pieces g218 g219 g164 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 4 (by exact @boundg219) (by exact @boundg164) (by decide) (by decide)

def g217p8 : Rule (edge g217) :=
  labelled_rule g217 g4 g218 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg218) (by decide) (by decide)

def g217p7 : Rule (edge g217) :=
  labelled_rule g217 g8 g211 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 16 (by exact @boundg8) (by exact @boundg211) (by decide) (by decide)

theorem targetg217at32 : Universal (edge g217) 32 :=
  by_window ([g217p8, g217p7] : List (Rule (edge g217))).get 32 0 16 (by decide) (by decide)

theorem fixed72s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g1) 7 2 true) 32 :=
  SingleCatalog.placed _ g217 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg217at32) (by decide)

def cell72s1 : ShortWindow.Cell := ⟨72,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g0) 8 true (edge ForkSavingsGroup4.g1) 7
    ForkSavingsGroup4.site072Labels ForkSavingsGroup4.site072Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed72s1)⟩

def g224 : Edges 18 := [(0,1), (0,8), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg224at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem targetg224at32mid : PortOrder.Middle (edge g224) 32 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g224) targetg224at32grade 32 13 17 {12}
    [(7,12,true,0), (15,12,false,0), (1,7,true,0), (16,15,false,0), (0,1,false,0), (2,1,false,0), (8,0,true,0), (3,2,true,0), (9,8,false,0), (4,3,true,0), (10,9,true,0), (5,4,false,0), (6,4,false,0), (11,10,false,0), (17,15,false,0), (13,12,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g224) (edge g2) targetg224at32grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g225 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (8,7), (8,9), (10,9), (11,6), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g226 : Edges 13 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g227 : Edges 12 := [(1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg227 : Universal (edge g227) 14 :=
  combine_pieces g227 g150 g5 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg150) (by exact @boundg5) (by decide) (by decide)

def g226p1 : Rule (edge g226) :=
  labelled_rule g226 g4 g227 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg227) (by decide) (by decide)

def g228 : Edges 9 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0)]

def g229 : Edges 7 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0)]

theorem boundg229 : Universal (edge g229) 10 :=
  LeafCertificates.relabel g229 g163 ([1, 2, 3, 4, 5, 6, 0]).get false (by decide) (by decide) (by exact @boundg163) (by decide)

theorem boundg228 : Universal (edge g228) 10 :=
  combine_pieces g228 g229 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg229) (by exact @boundg18) (by decide) (by decide)

def g226p7 : Rule (edge g226) :=
  labelled_rule g226 g9 g228 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg9) (by exact @boundg228) (by decide) (by decide)

def g226p6 : Rule (edge g226) :=
  labelled_rule g226 g37 g168 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 8 (by exact @boundg37) (by exact @boundg168) (by decide) (by decide)

theorem boundg226 : Universal (edge g226) 18 :=
  by_window ([g226p1, g226p7, g226p6] : List (Rule (edge g226))).get 18 0 8 (by decide) (by decide)

theorem boundg225 : Universal (edge g225) 18 :=
  combine_pieces g225 g226 g143 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 4 (by exact @boundg226) (by exact @boundg143) (by decide) (by decide)

def g224p0 : Rule (edge g224) :=
  labelled_rule g224 g4 g225 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @boundg4) (by exact @boundg225) (by decide) (by decide)

def g230 : Edges 17 := [(0,7), (1,2), (2,3), (4,3), (5,3), (8,7), (8,9), (10,9), (11,6), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g231 : Edges 12 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g232 : Edges 5 := [(0,1), (1,2), (3,2), (4,2)]

theorem boundg232 : Universal (edge g232) 7 :=
  LeafCertificates.relabel g232 g151 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg151) (by decide)

theorem boundg231 : Universal (edge g231) 14 :=
  combine_pieces g231 g63 g232 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 7 (by exact @boundg63) (by exact @boundg232) (by decide) (by decide)

theorem boundg230 : Universal (edge g230) 19 :=
  combine_pieces g230 g158 g231 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 14 (by exact @boundg158) (by exact @boundg231) (by decide) (by decide)

def g224p1 : Rule (edge g224) :=
  labelled_rule g224 g230 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg230) (by exact @boundg4) (by decide) (by decide)

theorem targetg224at32 : Universal (edge g224) 32 :=
  ScoreSeed.by_scores ([g224p0, g224p1] : List (Rule (edge g224))).get 32 13 17 (by decide) targetg224at32mid

theorem fixed73s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g25) 7 2 false) 32 :=
  SingleCatalog.placed _ g224 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg224at32) (by decide)

def cell73s1 : ShortWindow.Cell := ⟨73,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g24) 8 false (edge ForkSavingsGroup4.g25) 7
    ForkSavingsGroup4.site073Labels ForkSavingsGroup4.site073Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed73s0)⟩

def g233 : Edges 18 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (9,8), (10,8), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg233at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem targetg233at32mid : PortOrder.Middle (edge g233) 32 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g233) targetg233at32grade 32 14 16 {12}
    [(11,12,true,0), (13,12,true,0), (15,12,false,0), (0,11,false,0), (16,15,false,0), (17,15,false,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,8,false,0), (10,8,false,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g233) (edge g2) targetg233at32grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g234 : Edges 17 := [(0,10), (2,1), (2,3), (2,4), (2,5), (7,6), (8,7), (9,7), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g235 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,5), (7,5)]

def g236 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (6,5), (7,6), (8,6)]

theorem boundg235 : Universal (edge g235) 12 :=
  LeafCertificates.relabel g235 g43 ([1, 0, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg43) (by decide)

theorem boundg236 : Universal (edge g236) 10 :=
  LeafCertificates.relabel g236 PortBatch.g865 ([5, 4, 6, 7, 8, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg865) (by decide)

theorem boundg234 : Universal (edge g234) 18 :=
  combine_pieces g234 g235 g236 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 10 (by exact @boundg235) (by exact @boundg236) (by decide) (by decide)

def g233p1 : Rule (edge g233) :=
  labelled_rule g233 g234 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg234) (by exact @boundg4) (by decide) (by decide)

def g237 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7), (9,7), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g238 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7), (9,7)]

def g239 : Edges 9 := [(1,0), (5,0), (6,5), (7,6), (8,6)]

def g240 : Edges 6 := [(1,0), (2,0), (3,2), (4,3), (5,3)]

def g241 : Edges 3 := []

def g242 : Edges 5 := [(1,0), (2,0), (3,2), (4,3)]

theorem boundg242 : Universal (edge g242) 5 :=
  LeafCertificates.relabel g242 g156 ([3, 4, 2, 1, 0]).get true (by decide) (by decide) (by exact @boundg156) (by decide)

def g240p4 : Rule (edge g240) :=
  labelled_rule g240 g4 g242 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg242) (by decide) (by decide)

def g240p3 : Rule (edge g240) :=
  labelled_rule g240 g18 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg18) (by exact @boundg9) (by decide) (by decide)

theorem boundg240 : Universal (edge g240) 8 :=
  by_window ([g240p4, g240p3] : List (Rule (edge g240))).get 8 0 4 (by decide) (by decide)

theorem boundg241 : Universal (edge g241) 3 :=
  LeafCertificates.relabel g241 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg239 : Universal (edge g239) 9 :=
  combine_pieces g239 g240 g241 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg240) (by exact @boundg241) (by decide) (by decide)

def g238p2 : Rule (edge g238) :=
  labelled_rule g238 g4 g239 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg239) (by decide) (by decide)

def g243 : Edges 4 := [(0,1), (0,2), (0,3)]

def g244 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg243 : Universal (edge g243) 6 :=
  LeafCertificates.relabel g243 g35 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg35) (by decide)

theorem boundg244 : Universal (edge g244) 6 :=
  LeafCertificates.relabel g244 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

def g238p1 : Rule (edge g238) :=
  labelled_rule g238 g243 g244 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 6 (by exact @boundg243) (by exact @boundg244) (by decide) (by decide)

theorem boundg238 : Universal (edge g238) 15 :=
  by_window ([g238p2, g238p1] : List (Rule (edge g238))).get 15 0 6 (by decide) (by decide)

theorem boundg237 : Universal (edge g237) 20 :=
  combine_pieces g237 g238 g63 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    15 10 (by exact @boundg238) (by exact @boundg63) (by decide) (by decide)

def g233p0 : Rule (edge g233) :=
  labelled_rule g233 g4 g237 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg237) (by decide) (by decide)

def g245 : Edges 14 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (9,8), (10,8)]

def g246 : Edges 12 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (9,8), (10,8)]

def g247 : Edges 11 := [(0,1), (0,10), (2,1), (6,1), (7,6), (8,7), (9,7)]

def g248 : Edges 8 := [(0,1), (0,7), (2,1), (3,1), (4,3), (5,4), (6,4)]

def g249 : Edges 7 := [(0,6), (3,2), (4,3), (5,3)]

def g250 : Edges 3 := [(0,2)]

theorem boundg250 : Universal (edge g250) 3 :=
  LeafCertificates.relabel g250 PortBatch.g117 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

theorem boundg249 : Universal (edge g249) 7 :=
  combine_pieces g249 g26 g250 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2]).get
    5 3 (by exact @boundg26) (by exact @boundg250) (by decide) (by decide)

def g248p1 : Rule (edge g248) :=
  labelled_rule g248 g249 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg249) (by exact @boundg4) (by decide) (by decide)

def g251 : Edges 4 := [(0,1), (0,3), (2,1)]

theorem boundg251 : Universal (edge g251) 4 :=
  LeafCertificates.relabel g251 g167 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @boundg167) (by decide)

def g248p3 : Rule (edge g248) :=
  labelled_rule g248 g9 g251 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3)]).get
    4 4 (by exact @boundg9) (by exact @boundg251) (by decide) (by decide)

theorem boundg248 : Universal (edge g248) 11 :=
  by_window ([g248p1, g248p3] : List (Rule (edge g248))).get 11 4 0 (by decide) (by decide)

theorem boundg247 : Universal (edge g247) 11 :=
  combine_pieces g247 g248 g241 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg248) (by exact @boundg241) (by decide) (by decide)

def g246p3 : Rule (edge g246) :=
  labelled_rule g246 g4 g247 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg4) (by exact @boundg247) (by decide) (by decide)

def g252 : Edges 7 := [(0,1), (0,6), (2,1), (3,2), (4,3), (5,3)]

def g253 : Edges 6 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg253 : Universal (edge g253) 6 :=
  LeafCertificates.relabel g253 PortBatch.g306 ([4, 0, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

def g252p0 : Rule (edge g252) :=
  labelled_rule g252 g4 g253 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg253) (by decide) (by decide)

def g252p3 : Rule (edge g252) :=
  labelled_rule g252 g18 g251 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3)]).get
    2 4 (by exact @boundg18) (by exact @boundg251) (by decide) (by decide)

theorem boundg252 : Universal (edge g252) 8 :=
  by_window ([g252p0, g252p3] : List (Rule (edge g252))).get 8 0 4 (by decide) (by decide)

def g246p2 : Rule (edge g246) :=
  labelled_rule g246 g243 g252 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 8 (by exact @boundg243) (by exact @boundg252) (by decide) (by decide)

theorem boundg246 : Universal (edge g246) 17 :=
  by_window ([g246p3, g246p2] : List (Rule (edge g246))).get 17 0 8 (by decide) (by decide)

theorem boundg245 : Universal (edge g245) 17 :=
  combine_pieces g245 g246 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    17 2 (by exact @boundg246) (by exact @boundg18) (by decide) (by decide)

def g233p12 : Rule (edge g233) :=
  labelled_rule g233 g9 g245 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 17 (by exact @boundg9) (by exact @boundg245) (by decide) (by decide)

theorem targetg233at32 : Universal (edge g233) 32 :=
  ScoreSeed.by_scores ([g233p1, g233p0, g233p12] : List (Rule (edge g233))).get 32 14 16 (by decide) targetg233at32mid

theorem fixed76s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g47) 11 2 false) 32 :=
  SingleCatalog.placed _ g233 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg233at32) (by decide)

def cell76s0 : ShortWindow.Cell := ⟨76,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g46) 12 true (edge ForkSavingsGroup4.g47) 11
    ForkSavingsGroup4.site076Labels ForkSavingsGroup4.site076Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed76s0)⟩

def g254 : Edges 18 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (9,8), (10,8), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def targetg254at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem targetg254at32mid : PortOrder.Middle (edge g254) 32 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g254) targetg254at32grade 32 14 16 {12}
    [(11,12,true,0), (13,12,true,0), (15,12,false,0), (0,11,false,0), (16,15,true,0), (17,15,true,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,8,false,0), (10,8,false,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g254) (edge g2) targetg254at32grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g255 : Edges 17 := [(0,10), (2,1), (2,3), (2,4), (2,5), (7,6), (8,7), (9,7), (11,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g256 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (5,6), (5,7)]

def g257 : Edges 4 := [(0,1)]

theorem boundg257 : Universal (edge g257) 4 :=
  LeafCertificates.relabel g257 g44 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg44) (by decide)

def g256p2 : Rule (edge g256) :=
  labelled_rule g256 g14 g257 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg14) (by exact @boundg257) (by decide) (by decide)

def g258 : Edges 7 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg258 : Universal (edge g258) 8 :=
  LeafCertificates.relabel g258 g46 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg46) (by decide)

def g256p5 : Rule (edge g256) :=
  labelled_rule g256 g4 g258 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg258) (by decide) (by decide)

theorem boundg256 : Universal (edge g256) 12 :=
  by_window ([g256p2, g256p5] : List (Rule (edge g256))).get 12 0 4 (by decide) (by decide)

theorem boundg255 : Universal (edge g255) 18 :=
  combine_pieces g255 g256 g236 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 10 (by exact @boundg256) (by exact @boundg236) (by decide) (by decide)

def g254p1 : Rule (edge g254) :=
  labelled_rule g254 g255 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg255) (by exact @boundg4) (by decide) (by decide)

def g259 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7), (9,7), (11,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg259 : Universal (edge g259) 20 :=
  combine_pieces g259 g238 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    15 10 (by exact @boundg238) (by exact @boundg19) (by decide) (by decide)

def g254p0 : Rule (edge g254) :=
  labelled_rule g254 g4 g259 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg259) (by decide) (by decide)

def g254p12 : Rule (edge g254) :=
  labelled_rule g254 g14 g245 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 17 (by exact @boundg14) (by exact @boundg245) (by decide) (by decide)

theorem targetg254at32 : Universal (edge g254) 32 :=
  ScoreSeed.by_scores ([g254p1, g254p0, g254p12] : List (Rule (edge g254))).get 32 14 16 (by decide) targetg254at32mid

theorem fixed76s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g47) 11 2 true) 32 :=
  SingleCatalog.placed _ g254 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg254at32) (by decide)

def cell76s1 : ShortWindow.Cell := ⟨76,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g46) 12 true (edge ForkSavingsGroup4.g47) 11
    ForkSavingsGroup4.site076Labels ForkSavingsGroup4.site076Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed76s1)⟩

def g260 : Edges 18 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g261 : Edges 4 := []

def g262 : Edges 13 := [(0,1), (0,4), (0,5), (0,6), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg261 : Universal (edge g261) 4 :=
  LeafCertificates.relabel g261 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

def g263 : Edges 11 := [(0,1), (0,2), (0,3), (0,4), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g263p0 : Rule (edge g263) :=
  labelled_rule g263 g37 g261 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg37) (by exact @boundg261) (by decide) (by decide)

def g264 : Edges 7 := [(0,1), (0,2), (0,3), (0,4)]

theorem boundg264 : Universal (edge g264) 8 :=
  LeafCertificates.relabel g264 PortBatch.g802 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg802) (by decide)

def g263p5 : Rule (edge g263) :=
  labelled_rule g263 g9 g264 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg9) (by exact @boundg264) (by decide) (by decide)

theorem boundg263 : Universal (edge g263) 16 :=
  by_window ([g263p0, g263p5] : List (Rule (edge g263))).get 16 4 4 (by decide) (by decide)

theorem boundg262 : Universal (edge g262) 16 :=
  combine_pieces g262 g263 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg263) (by exact @boundg18) (by decide) (by decide)

def g260p2 : Rule (edge g260) :=
  labelled_rule g260 g261 g262 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 16 (by exact @boundg261) (by exact @boundg262) (by decide) (by decide)

def g265 : Edges 17 := [(0,1), (0,8), (0,9), (0,10), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g266 : Edges 10 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1)]

def g267 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1)]

theorem boundg267 : Universal (edge g267) 11 :=
  LeafCertificates.relabel g267 PendantCases.g671 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg671) (by decide)

theorem boundg266 : Universal (edge g266) 11 :=
  combine_pieces g266 g267 g241 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    11 3 (by exact @boundg267) (by exact @boundg241) (by decide) (by decide)

def g265p0 : Rule (edge g265) :=
  labelled_rule g265 g37 g266 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 11 (by exact @boundg37) (by exact @boundg266) (by decide) (by decide)

def g265p2 : Rule (edge g265) :=
  labelled_rule g265 g241 g262 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 16 (by exact @boundg241) (by exact @boundg262) (by decide) (by decide)

def g268 : Edges 16 := [(0,1), (0,8), (0,9), (0,10), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (11,0), (11,12), (11,13), (14,11), (15,14)]

def g269 : Edges 5 := [(0,1), (0,2), (3,0), (4,3)]

theorem boundg269 : Universal (edge g269) 6 :=
  LeafCertificates.relabel g269 g244 ([2, 3, 4, 1, 0]).get true (by decide) (by decide) (by exact @boundg244) (by decide)

def g268p0 : Rule (edge g268) :=
  labelled_rule g268 g269 g266 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 11 (by exact @boundg269) (by exact @boundg266) (by decide) (by decide)

def g270 : Edges 13 := [(0,1), (0,8), (0,9), (0,10), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2)]

def g271 : Edges 11 := [(0,1), (0,8), (0,9), (0,10), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2)]

def g271p0 : Rule (edge g271) :=
  labelled_rule g271 g4 g266 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg4) (by exact @boundg266) (by decide) (by decide)

def g272 : Edges 7 := [(0,1), (0,4), (0,5), (0,6)]

theorem boundg272 : Universal (edge g272) 8 :=
  LeafCertificates.relabel g272 g264 ([0, 1, 5, 6, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg264) (by decide)

def g271p2 : Rule (edge g271) :=
  labelled_rule g271 g241 g272 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 8 (by exact @boundg241) (by exact @boundg272) (by decide) (by decide)

theorem boundg271 : Universal (edge g271) 16 :=
  by_window ([g271p0, g271p2] : List (Rule (edge g271))).get 16 0 8 (by decide) (by decide)

theorem boundg270 : Universal (edge g270) 16 :=
  combine_pieces g270 g271 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1]).get
    16 2 (by exact @boundg271) (by exact @boundg18) (by decide) (by decide)

def g268p11 : Rule (edge g268) :=
  labelled_rule g268 g65 g270 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1]).get
    2 16 (by exact @boundg65) (by exact @boundg270) (by decide) (by decide)

def g273 : Edges 15 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (2,4), (5,2), (6,2), (10,0), (10,11), (10,12), (13,10), (14,13)]

def g274 : Edges 9 := [(1,0), (1,2), (1,3), (4,1), (5,1)]

theorem boundg274 : Universal (edge g274) 9 :=
  LeafCertificates.relabel g274 PendantCases.g400 ([5, 4, 6, 7, 0, 8, 1, 2, 3]).get true (by decide) (by decide) (by exact @PendantCases.boundg400) (by decide)

def g273p0 : Rule (edge g273) :=
  labelled_rule g273 g269 g274 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 9 (by exact @boundg269) (by exact @boundg274) (by decide) (by decide)

def g275 : Edges 12 := [(0,1), (0,4), (0,5), (0,6), (7,0), (7,8), (7,9), (10,7), (11,10)]

def g276 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (5,0), (5,6), (5,7), (8,5), (9,8)]

def g276p0 : Rule (edge g276) :=
  labelled_rule g276 g269 g261 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 4 (by exact @boundg269) (by exact @boundg261) (by decide) (by decide)

def g276p5 : Rule (edge g276) :=
  labelled_rule g276 g65 g264 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 8 (by exact @boundg65) (by exact @boundg264) (by decide) (by decide)

theorem boundg276 : Universal (edge g276) 14 :=
  by_window ([g276p0, g276p5] : List (Rule (edge g276))).get 14 2 4 (by decide) (by decide)

theorem boundg275 : Universal (edge g275) 14 :=
  combine_pieces g275 g276 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg276) (by exact @boundg18) (by decide) (by decide)

def g273p2 : Rule (edge g273) :=
  labelled_rule g273 g18 g275 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 14 (by exact @boundg18) (by exact @boundg275) (by decide) (by decide)

def g277 : Edges 13 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (2,4), (5,2), (6,2), (10,0), (10,11), (10,12)]

def g277p0 : Rule (edge g277) :=
  labelled_rule g277 g14 g274 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg14) (by exact @boundg274) (by decide) (by decide)

def g278 : Edges 12 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (2,4), (5,2), (6,2)]

def g279 : Edges 10 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (2,4), (5,2), (6,2)]

noncomputable def middle15grade : Fin 10 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g279) 15 4 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g279) middle15grade 15 4 7 {0}
    [(1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (7,0,true,0), (8,0,true,0), (9,0,true,0), (5,2,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g279) (edge g2) middle15grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g279p0 : Rule (edge g279) :=
  labelled_rule g279 g4 g274 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg274) (by decide) (by decide)

def g280 : Edges 9 := [(0,6), (0,7), (0,8), (1,2), (1,3), (4,1), (5,1)]

def g281 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

theorem boundg281 : Universal (edge g281) 7 :=
  LeafCertificates.relabel g281 PortBatch.g90 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem boundg280 : Universal (edge g280) 11 :=
  combine_pieces g280 g243 g281 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3]).get
    6 7 (by exact @boundg243) (by exact @boundg281) (by decide) (by decide)

def g279p1 : Rule (edge g279) :=
  labelled_rule g279 g280 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 0 (by exact @boundg280) (by exact @boundg4) (by decide) (by decide)

def g279p2 : Rule (edge g279) :=
  labelled_rule g279 g18 g272 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 8 (by exact @boundg18) (by exact @boundg272) (by decide) (by decide)

theorem boundg279 : Universal (edge g279) 15 :=
  ScoreSeed.by_scores ([g279p0, g279p1, g279p2] : List (Rule (edge g279))).get 15 4 7 (by decide) middle15

theorem boundg278 : Universal (edge g278) 15 :=
  combine_pieces g278 g279 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1]).get
    15 2 (by exact @boundg279) (by exact @boundg18) (by decide) (by decide)

def g277p10 : Rule (edge g277) :=
  labelled_rule g277 g4 g278 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @boundg4) (by exact @boundg278) (by decide) (by decide)

def g282 : Edges 10 := [(0,1), (0,4), (0,5), (0,6), (7,0), (7,8), (7,9)]

def g283 : Edges 8 := [(0,1), (0,2), (0,3), (0,4), (5,0), (5,6), (5,7)]

theorem boundg283 : Universal (edge g283) 12 :=
  LeafCertificates.relabel g283 PendantCases.g56 ([1, 2, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PendantCases.boundg56) (by decide)

theorem boundg282 : Universal (edge g282) 12 :=
  combine_pieces g282 g283 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 2 (by exact @boundg283) (by exact @boundg18) (by decide) (by decide)

def g277p2 : Rule (edge g277) :=
  labelled_rule g277 g18 g282 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 12 (by exact @boundg18) (by exact @boundg282) (by decide) (by decide)

theorem boundg277 : Universal (edge g277) 18 :=
  by_window ([g277p0, g277p10, g277p2] : List (Rule (edge g277))).get 18 0 9 (by decide) (by decide)

def g273p13 : Rule (edge g273) :=
  labelled_rule g273 g2 g277 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0]).get
    1 18 (by exact @boundg2) (by exact @boundg277) (by decide) (by decide)

theorem boundg273 : Universal (edge g273) 20 :=
  by_window ([g273p0, g273p2, g273p13] : List (Rule (edge g273))).get 20 1 9 (by decide) (by decide)

def g268p5 : Rule (edge g268) :=
  labelled_rule g268 g4 g273 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg4) (by exact @boundg273) (by decide) (by decide)

theorem boundg268 : Universal (edge g268) 22 :=
  by_window ([g268p0, g268p11, g268p5] : List (Rule (edge g268))).get 22 0 11 (by decide) (by decide)

def g265p15 : Rule (edge g265) :=
  labelled_rule g265 g4 g268 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inr ()), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg268) (by decide) (by decide)

theorem boundg265 : Universal (edge g265) 25 :=
  by_window ([g265p0, g265p2, g265p15] : List (Rule (edge g265))).get 25 0 11 (by decide) (by decide)

def g260p5 : Rule (edge g260) :=
  labelled_rule g260 g4 g265 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 25 (by exact @boundg4) (by exact @boundg265) (by decide) (by decide)

theorem proofr77s0 : Universal (edge g260) 32 :=
  by_window ([g260p2, g260p5] : List (Rule (edge g260))).get 32 0 16 (by decide) (by decide)

theorem fixed77s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g56) 0 2 false) 32 :=
  SingleCatalog.placed _ g260 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr77s0) (by decide)

def cell77s0 : ShortWindow.Cell := ⟨77,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g55) 9 true (edge ForkSavingsGroup4.g56) 0
    ForkSavingsGroup4.site077Labels ForkSavingsGroup4.site077Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed77s0)⟩

def g284 : Edges 18 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g285 : Edges 13 := [(0,1), (0,4), (0,5), (0,6), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g286 : Edges 11 := [(0,1), (0,2), (0,3), (0,4), (5,0), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g286p5 : Rule (edge g286) :=
  labelled_rule g286 g14 g264 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg14) (by exact @boundg264) (by decide) (by decide)

def g287 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (5,0), (5,6), (5,7)]

theorem boundg287 : Universal (edge g287) 12 :=
  LeafCertificates.relabel g287 g282 ([0, 1, 4, 5, 6, 7, 8, 9, 2, 3]).get false (by decide) (by decide) (by exact @boundg282) (by decide)

def g286p8 : Rule (edge g286) :=
  labelled_rule g286 g4 g287 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg287) (by decide) (by decide)

theorem boundg286 : Universal (edge g286) 16 :=
  by_window ([g286p5, g286p8] : List (Rule (edge g286))).get 16 0 8 (by decide) (by decide)

theorem boundg285 : Universal (edge g285) 16 :=
  combine_pieces g285 g286 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg286) (by exact @boundg18) (by decide) (by decide)

def g284p2 : Rule (edge g284) :=
  labelled_rule g284 g261 g285 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 16 (by exact @boundg261) (by exact @boundg285) (by decide) (by decide)

def g288 : Edges 17 := [(0,1), (0,8), (0,9), (0,10), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g288p0 : Rule (edge g288) :=
  labelled_rule g288 g8 g266 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 11 (by exact @boundg8) (by exact @boundg266) (by decide) (by decide)

def g288p2 : Rule (edge g288) :=
  labelled_rule g288 g241 g285 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 16 (by exact @boundg241) (by exact @boundg285) (by decide) (by decide)

def g289 : Edges 16 := [(0,1), (0,8), (0,9), (0,10), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (11,0), (11,12), (11,13)]

def g290 : Edges 14 := [(0,1), (0,8), (0,9), (0,10), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (11,0), (11,12), (11,13)]

def g290p0 : Rule (edge g290) :=
  labelled_rule g290 g14 g266 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg14) (by exact @boundg266) (by decide) (by decide)

def g290p5 : Rule (edge g290) :=
  labelled_rule g290 g4 g277 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg4) (by exact @boundg277) (by decide) (by decide)

theorem boundg290 : Universal (edge g290) 22 :=
  by_window ([g290p0, g290p5] : List (Rule (edge g290))).get 22 0 11 (by decide) (by decide)

theorem boundg289 : Universal (edge g289) 22 :=
  combine_pieces g289 g290 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    22 2 (by exact @boundg290) (by exact @boundg18) (by decide) (by decide)

def g288p14 : Rule (edge g288) :=
  labelled_rule g288 g4 g289 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg289) (by decide) (by decide)

theorem boundg288 : Universal (edge g288) 25 :=
  by_window ([g288p0, g288p2, g288p14] : List (Rule (edge g288))).get 25 0 11 (by decide) (by decide)

def g284p5 : Rule (edge g284) :=
  labelled_rule g284 g4 g288 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 25 (by exact @boundg4) (by exact @boundg288) (by decide) (by decide)

theorem proofr77s1 : Universal (edge g284) 32 :=
  by_window ([g284p2, g284p5] : List (Rule (edge g284))).get 32 0 16 (by decide) (by decide)

theorem fixed77s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g56) 0 2 true) 32 :=
  SingleCatalog.placed _ g284 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr77s1) (by decide)

def cell77s1 : ShortWindow.Cell := ⟨77,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g55) 9 true (edge ForkSavingsGroup4.g56) 0
    ForkSavingsGroup4.site077Labels ForkSavingsGroup4.site077Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed77s1)⟩

def g291 : Edges 18 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g292 : Edges 5 := []

def g293 : Edges 12 := [(0,1), (0,3), (0,4), (0,5), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg292 : Universal (edge g292) 5 :=
  LeafCertificates.relabel g292 PendantCases.g98 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg98) (by decide)

theorem boundg293 : Universal (edge g293) 16 :=
  combine_pieces g293 g263 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 1 (by exact @boundg263) (by exact @boundg2) (by decide) (by decide)

def g291p2 : Rule (edge g291) :=
  labelled_rule g291 g292 g293 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    5 16 (by exact @boundg292) (by exact @boundg293) (by decide) (by decide)

def g294 : Edges 17 := [(0,1), (0,8), (0,9), (0,10), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g295 : Edges 10 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1)]

theorem boundg295 : Universal (edge g295) 11 :=
  LeafCertificates.relabel g295 PendantCases.g749 ([5, 0, 6, 1, 2, 3, 4, 7, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg749) (by decide)

def g294p0 : Rule (edge g294) :=
  labelled_rule g294 g37 g295 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 11 (by exact @boundg37) (by exact @boundg295) (by decide) (by decide)

def g294p2 : Rule (edge g294) :=
  labelled_rule g294 g261 g293 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 16 (by exact @boundg261) (by exact @boundg293) (by decide) (by decide)

def g296 : Edges 16 := [(0,1), (0,8), (0,9), (0,10), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (11,0), (11,12), (11,13), (14,11), (15,14)]

def g296p0 : Rule (edge g296) :=
  labelled_rule g296 g269 g295 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 11 (by exact @boundg269) (by exact @boundg295) (by decide) (by decide)

def g297 : Edges 13 := [(0,1), (0,8), (0,9), (0,10), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2)]

def g298 : Edges 11 := [(0,1), (0,8), (0,9), (0,10), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2)]

def g298p0 : Rule (edge g298) :=
  labelled_rule g298 g4 g295 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg4) (by exact @boundg295) (by decide) (by decide)

def g299 : Edges 6 := [(0,1), (0,3), (0,4), (0,5)]

theorem boundg299 : Universal (edge g299) 8 :=
  LeafCertificates.relabel g299 PortBatch.g618 ([1, 0, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg618) (by decide)

def g298p2 : Rule (edge g298) :=
  labelled_rule g298 g261 g299 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @boundg261) (by exact @boundg299) (by decide) (by decide)

theorem boundg298 : Universal (edge g298) 16 :=
  by_window ([g298p0, g298p2] : List (Rule (edge g298))).get 16 0 8 (by decide) (by decide)

theorem boundg297 : Universal (edge g297) 16 :=
  combine_pieces g297 g298 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1]).get
    16 2 (by exact @boundg298) (by exact @boundg18) (by decide) (by decide)

def g296p11 : Rule (edge g296) :=
  labelled_rule g296 g65 g297 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1]).get
    2 16 (by exact @boundg65) (by exact @boundg297) (by decide) (by decide)

def g300 : Edges 15 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2), (10,0), (10,11), (10,12), (13,10), (14,13)]

def g301 : Edges 9 := [(1,0), (1,2), (3,1), (4,1), (5,1)]

theorem boundg301 : Universal (edge g301) 9 :=
  LeafCertificates.relabel g301 g274 ([4, 1, 5, 0, 2, 3, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg274) (by decide)

def g300p0 : Rule (edge g300) :=
  labelled_rule g300 g269 g301 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 9 (by exact @boundg269) (by exact @boundg301) (by decide) (by decide)

def g302 : Edges 11 := [(0,1), (0,3), (0,4), (0,5), (6,0), (6,7), (6,8), (9,6), (10,9)]

theorem boundg302 : Universal (edge g302) 14 :=
  combine_pieces g302 g276 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg276) (by exact @boundg2) (by decide) (by decide)

def g300p2 : Rule (edge g300) :=
  labelled_rule g300 g241 g302 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 14 (by exact @boundg241) (by exact @boundg302) (by decide) (by decide)

def g303 : Edges 12 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2)]

def g304 : Edges 10 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2)]

theorem boundg304 : Universal (edge g304) 15 :=
  LeafCertificates.relabel g304 PendantCases.g402 ([1, 0, 5, 9, 6, 7, 8, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg402) (by decide)

theorem boundg303 : Universal (edge g303) 15 :=
  combine_pieces g303 g304 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1]).get
    15 2 (by exact @boundg304) (by exact @boundg18) (by decide) (by decide)

def g300p10 : Rule (edge g300) :=
  labelled_rule g300 g65 g303 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1]).get
    2 15 (by exact @boundg65) (by exact @boundg303) (by decide) (by decide)

def g305 : Edges 13 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2), (10,0), (10,11), (10,12)]

def g305p0 : Rule (edge g305) :=
  labelled_rule g305 g14 g301 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg14) (by exact @boundg301) (by decide) (by decide)

def g305p10 : Rule (edge g305) :=
  labelled_rule g305 g4 g303 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @boundg4) (by exact @boundg303) (by decide) (by decide)

def g306 : Edges 9 := [(0,1), (0,3), (0,4), (0,5), (6,0), (6,7), (6,8)]

theorem boundg306 : Universal (edge g306) 12 :=
  LeafCertificates.relabel g306 PendantCases.g643 ([1, 2, 6, 3, 4, 5, 0, 7, 8]).get false (by decide) (by decide) (by exact @PendantCases.boundg643) (by decide)

def g305p2 : Rule (edge g305) :=
  labelled_rule g305 g241 g306 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @boundg241) (by exact @boundg306) (by decide) (by decide)

theorem boundg305 : Universal (edge g305) 18 :=
  by_window ([g305p0, g305p10, g305p2] : List (Rule (edge g305))).get 18 0 9 (by decide) (by decide)

def g300p13 : Rule (edge g300) :=
  labelled_rule g300 g2 g305 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0]).get
    1 18 (by exact @boundg2) (by exact @boundg305) (by decide) (by decide)

theorem boundg300 : Universal (edge g300) 20 :=
  by_window ([g300p0, g300p2, g300p10, g300p13] : List (Rule (edge g300))).get 20 1 9 (by decide) (by decide)

def g296p4 : Rule (edge g296) :=
  labelled_rule g296 g4 g300 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg4) (by exact @boundg300) (by decide) (by decide)

theorem boundg296 : Universal (edge g296) 22 :=
  by_window ([g296p0, g296p11, g296p4] : List (Rule (edge g296))).get 22 0 11 (by decide) (by decide)

def g294p15 : Rule (edge g294) :=
  labelled_rule g294 g4 g296 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inr ()), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg296) (by decide) (by decide)

theorem boundg294 : Universal (edge g294) 26 :=
  by_window ([g294p0, g294p2, g294p15] : List (Rule (edge g294))).get 26 0 11 (by decide) (by decide)

def g291p4 : Rule (edge g291) :=
  labelled_rule g291 g4 g294 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg4) (by exact @boundg294) (by decide) (by decide)

theorem proofr78s0 : Universal (edge g291) 32 :=
  by_window ([g291p2, g291p4] : List (Rule (edge g291))).get 32 0 16 (by decide) (by decide)

theorem fixed78s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g65) 0 2 false) 32 :=
  SingleCatalog.placed _ g291 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr78s0) (by decide)

def cell78s0 : ShortWindow.Cell := ⟨78,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g64) 9 true (edge ForkSavingsGroup4.g65) 0
    ForkSavingsGroup4.site078Labels ForkSavingsGroup4.site078Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed78s0)⟩

def g307 : Edges 18 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g308 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g309 : Edges 8 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1)]

theorem boundg309 : Universal (edge g309) 13 :=
  LeafCertificates.relabel g309 PendantCases.g761 ([0, 1, 7, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg761) (by decide)

theorem boundg308 : Universal (edge g308) 13 :=
  combine_pieces g308 g309 g241 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    13 3 (by exact @boundg309) (by exact @boundg241) (by decide) (by decide)

def g307p0 : Rule (edge g307) :=
  labelled_rule g307 g8 g308 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg8) (by exact @boundg308) (by decide) (by decide)

def g310 : Edges 17 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (12,14)]

def g311 : Edges 15 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (12,14)]

def g311p0 : Rule (edge g311) :=
  labelled_rule g311 g14 g308 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 13 (by exact @boundg14) (by exact @boundg308) (by decide) (by decide)

def g312 : Edges 14 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2)]

def g313 : Edges 12 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2)]

def g313p0 : Rule (edge g313) :=
  labelled_rule g313 g4 g308 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg308) (by decide) (by decide)

def g313p2 : Rule (edge g313) :=
  labelled_rule g313 g292 g299 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 8 (by exact @boundg292) (by exact @boundg299) (by decide) (by decide)

theorem boundg313 : Universal (edge g313) 18 :=
  by_window ([g313p0, g313p2] : List (Rule (edge g313))).get 18 0 8 (by decide) (by decide)

theorem boundg312 : Universal (edge g312) 18 :=
  combine_pieces g312 g313 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    18 2 (by exact @boundg313) (by exact @boundg18) (by decide) (by decide)

def g311p12 : Rule (edge g311) :=
  labelled_rule g311 g4 g312 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @boundg4) (by exact @boundg312) (by decide) (by decide)

def g311p2 : Rule (edge g311) :=
  labelled_rule g311 g292 g306 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    5 12 (by exact @boundg292) (by exact @boundg306) (by decide) (by decide)

theorem boundg311 : Universal (edge g311) 24 :=
  by_window ([g311p0, g311p12, g311p2] : List (Rule (edge g311))).get 24 0 12 (by decide) (by decide)

theorem boundg310 : Universal (edge g310) 24 :=
  combine_pieces g310 g311 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inr 0, .inr 1]).get
    24 2 (by exact @boundg311) (by exact @boundg18) (by decide) (by decide)

def g307p15 : Rule (edge g307) :=
  labelled_rule g307 g4 g310 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inr ()), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg310) (by decide) (by decide)

theorem proofr78s1 : Universal (edge g307) 32 :=
  by_window ([g307p0, g307p15] : List (Rule (edge g307))).get 32 0 13 (by decide) (by decide)

theorem fixed78s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g65) 0 2 true) 32 :=
  SingleCatalog.placed _ g307 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr78s1) (by decide)

def cell78s1 : ShortWindow.Cell := ⟨78,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g64) 9 true (edge ForkSavingsGroup4.g65) 0
    ForkSavingsGroup4.site078Labels ForkSavingsGroup4.site078Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed78s1)⟩

def g314 : Edges 18 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g315 : Edges 6 := []

theorem boundg315 : Universal (edge g315) 6 :=
  LeafCertificates.relabel g315 PortBatch.g640 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg640) (by decide)

def g314p2 : Rule (edge g314) :=
  labelled_rule g314 g315 g263 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    6 16 (by exact @boundg315) (by exact @boundg263) (by decide) (by decide)

def g316 : Edges 17 := [(0,1), (0,8), (0,9), (0,10), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g317 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1)]

theorem boundg317 : Universal (edge g317) 11 :=
  LeafCertificates.relabel g317 PendantCases.g825 ([6, 0, 1, 2, 3, 4, 5, 7, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg825) (by decide)

def g316p0 : Rule (edge g316) :=
  labelled_rule g316 g37 g317 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 11 (by exact @boundg37) (by exact @boundg317) (by decide) (by decide)

def g318 : Edges 13 := [(0,1), (0,8), (0,9), (0,10), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2)]

def g319 : Edges 11 := [(0,1), (0,8), (0,9), (0,10), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2)]

def g319p0 : Rule (edge g319) :=
  labelled_rule g319 g4 g317 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg4) (by exact @boundg317) (by decide) (by decide)

def g320 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

theorem boundg320 : Universal (edge g320) 8 :=
  LeafCertificates.relabel g320 PortBatch.g84 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

def g319p2 : Rule (edge g319) :=
  labelled_rule g319 g292 g320 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 8 (by exact @boundg292) (by exact @boundg320) (by decide) (by decide)

theorem boundg319 : Universal (edge g319) 16 :=
  by_window ([g319p0, g319p2] : List (Rule (edge g319))).get 16 0 8 (by decide) (by decide)

theorem boundg318 : Universal (edge g318) 16 :=
  combine_pieces g318 g319 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1]).get
    16 2 (by exact @boundg319) (by exact @boundg18) (by decide) (by decide)

def g316p11 : Rule (edge g316) :=
  labelled_rule g316 g9 g318 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 16 (by exact @boundg9) (by exact @boundg318) (by decide) (by decide)

def g321 : Edges 14 := [(0,1), (0,8), (0,9), (0,10), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (11,0), (11,12), (11,13)]

def g321p0 : Rule (edge g321) :=
  labelled_rule g321 g14 g317 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg14) (by exact @boundg317) (by decide) (by decide)

def g321p11 : Rule (edge g321) :=
  labelled_rule g321 g4 g318 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg318) (by decide) (by decide)

theorem boundg321 : Universal (edge g321) 22 :=
  by_window ([g321p0, g321p11] : List (Rule (edge g321))).get 22 0 11 (by decide) (by decide)

def g316p14 : Rule (edge g316) :=
  labelled_rule g316 g18 g321 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inl 0, .inl 1]).get
    2 22 (by exact @boundg18) (by exact @boundg321) (by decide) (by decide)

theorem boundg316 : Universal (edge g316) 26 :=
  by_window ([g316p0, g316p11, g316p14] : List (Rule (edge g316))).get 26 2 11 (by decide) (by decide)

def g314p3 : Rule (edge g314) :=
  labelled_rule g314 g4 g316 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg4) (by exact @boundg316) (by decide) (by decide)

theorem proofr79s0 : Universal (edge g314) 32 :=
  by_window ([g314p2, g314p3] : List (Rule (edge g314))).get 32 0 16 (by decide) (by decide)

theorem fixed79s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g74) 0 2 false) 32 :=
  SingleCatalog.placed _ g314 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr79s0) (by decide)

def cell79s0 : ShortWindow.Cell := ⟨79,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g73) 9 true (edge ForkSavingsGroup4.g74) 0
    ForkSavingsGroup4.site079Labels ForkSavingsGroup4.site079Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed79s0)⟩

def g322 : Edges 18 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g323 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g324 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1)]

theorem boundg324 : Universal (edge g324) 13 :=
  LeafCertificates.relabel g324 PendantCases.g663 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PendantCases.boundg663) (by decide)

theorem boundg323 : Universal (edge g323) 13 :=
  combine_pieces g323 g324 g241 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    13 3 (by exact @boundg324) (by exact @boundg241) (by decide) (by decide)

def g322p0 : Rule (edge g322) :=
  labelled_rule g322 g8 g323 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg8) (by exact @boundg323) (by decide) (by decide)

def g325 : Edges 17 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (12,14)]

def g326 : Edges 15 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (12,14)]

def g326p0 : Rule (edge g326) :=
  labelled_rule g326 g14 g323 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 13 (by exact @boundg14) (by exact @boundg323) (by decide) (by decide)

def g327 : Edges 14 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2)]

def g328 : Edges 12 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2)]

def g328p0 : Rule (edge g328) :=
  labelled_rule g328 g4 g323 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg323) (by decide) (by decide)

def g328p2 : Rule (edge g328) :=
  labelled_rule g328 g315 g320 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 8 (by exact @boundg315) (by exact @boundg320) (by decide) (by decide)

theorem boundg328 : Universal (edge g328) 19 :=
  by_window ([g328p0, g328p2] : List (Rule (edge g328))).get 19 0 8 (by decide) (by decide)

theorem boundg327 : Universal (edge g327) 19 :=
  combine_pieces g327 g328 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    19 2 (by exact @boundg328) (by exact @boundg18) (by decide) (by decide)

def g326p12 : Rule (edge g326) :=
  labelled_rule g326 g4 g327 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13)]).get
    0 19 (by exact @boundg4) (by exact @boundg327) (by decide) (by decide)

def g326p2 : Rule (edge g326) :=
  labelled_rule g326 g315 g283 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    6 12 (by exact @boundg315) (by exact @boundg283) (by decide) (by decide)

theorem boundg326 : Universal (edge g326) 24 :=
  by_window ([g326p0, g326p12, g326p2] : List (Rule (edge g326))).get 24 0 12 (by decide) (by decide)

theorem boundg325 : Universal (edge g325) 24 :=
  combine_pieces g325 g326 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inr 0, .inr 1]).get
    24 2 (by exact @boundg326) (by exact @boundg18) (by decide) (by decide)

def g322p15 : Rule (edge g322) :=
  labelled_rule g322 g4 g325 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inr ()), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg325) (by decide) (by decide)

theorem proofr79s1 : Universal (edge g322) 32 :=
  by_window ([g322p0, g322p15] : List (Rule (edge g322))).get 32 0 13 (by decide) (by decide)

theorem fixed79s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g74) 0 2 true) 32 :=
  SingleCatalog.placed _ g322 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr79s1) (by decide)

def cell79s1 : ShortWindow.Cell := ⟨79,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g73) 9 true (edge ForkSavingsGroup4.g74) 0
    ForkSavingsGroup4.site079Labels ForkSavingsGroup4.site079Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed79s1)⟩

def cells : List ShortWindow.Cell := [cell61s1, cell62s0, cell63s0, cell63s1, cell64s0, cell65s0, cell65s1, cell68s0, cell69s0, cell69s1, cell71s0, cell71s1, cell72s0, cell72s1, cell73s1, cell76s0, cell76s1, cell77s0, cell77s1, cell78s0, cell78s1, cell79s0, cell79s1]

end SumnerLocal.ThreeArmBounds.Pivot.ShortT2Group3
