import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCorners54
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (1,7), (2,3), (2,4), (5,2), (6,2), (8,7), (9,7), (10,7), (11,7), (12,0), (12,13), (14,12), (15,12)]

def g1 : Edges 15 := [(1,0), (1,2), (2,3), (2,4), (5,2), (6,2), (11,0), (11,12), (13,11), (14,11)]

def g2 : Edges 0 := []

def g3 : Edges 11 := [(1,0), (1,2), (2,3), (2,4), (5,2), (6,2), (7,0), (7,8), (9,7), (10,7)]

def g4 : Edges 4 := []

def g5 : Edges 11 := [(0,1), (0,7), (2,1), (2,5), (2,6), (3,2), (4,2), (7,9), (7,10), (8,7)]

def g6 : Edges 1 := []

theorem boundg6 : Universal (edge g6) 1 :=
  LeafCertificates.relabel g6 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 11 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g5) 15 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g5) middle0grade 15 5 7 {2}
    [(1,2,true,0), (5,2,true,0), (0,1,false,0), (7,0,true,0), (9,7,true,0), (10,7,true,0), (6,2,true,0), (3,2,false,0), (8,7,false,0), (4,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g5) (edge g6) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g7 : Edges 8 := [(1,0), (4,0), (4,5), (6,4), (7,4)]

def g8 : Edges 2 := []

theorem boundg7 : Universal (edge g7) 8 :=
  LeafCertificates.relabel g7 PortBatch.g437 ([1, 2, 4, 5, 0, 3, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg437) (by decide)

theorem boundg8 : Universal (edge g8) 2 :=
  LeafCertificates.relabel g8 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

def g3p2 : Rule (edge g3) :=
  labelled_rule g3 g7 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 2 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

def g9 : Edges 10 := [(1,2), (1,3), (4,1), (5,1), (6,0), (6,7), (8,6), (9,6)]

theorem boundg2 : Universal (edge g2) 0 :=
  LeafCertificates.relabel g2 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g10 : Edges 5 := [(1,0), (1,2), (3,1), (4,1)]

def g11 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

theorem boundg10 : Universal (edge g10) 7 :=
  LeafCertificates.relabel g10 PortBatch.g90 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem boundg11 : Universal (edge g11) 7 :=
  LeafCertificates.relabel g11 g10 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg10) (by decide)

theorem boundg9 : Universal (edge g9) 12 :=
  combine_pieces g9 g10 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 7 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

def g3p1 : Rule (edge g3) :=
  labelled_rule g3 g2 g9 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg2) (by exact @boundg9) (by decide) (by decide)

def g12 : Edges 10 := [(0,1), (1,2), (1,3), (4,1), (5,1), (6,7), (8,6), (9,6)]

theorem boundg12 : Universal (edge g12) 11 :=
  LeafCertificates.relabel g12 PortBatch.g475 ([7, 5, 4, 6, 8, 9, 1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg475) (by decide)

def g3p0 : Rule (edge g3) :=
  labelled_rule g3 g12 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg12) (by exact @boundg2) (by decide) (by decide)

def g13 : Edges 8 := [(1,0), (1,2), (2,3), (2,4), (5,2), (6,2)]

def g14 : Edges 7 := [(1,0), (1,2), (2,3), (2,4), (5,2), (6,2)]

def g15 : Edges 4 := [(1,0)]

theorem boundg15 : Universal (edge g15) 4 :=
  LeafCertificates.relabel g15 PortPilot.g63 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg63) (by decide)

def g14p2 : Rule (edge g14) :=
  labelled_rule g14 g15 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3]).get
    4 2 (by exact @boundg15) (by exact @boundg8) (by decide) (by decide)

def g16 : Edges 6 := [(1,0), (1,2), (2,3), (4,2), (5,2)]

theorem boundg16 : Universal (edge g16) 8 :=
  LeafCertificates.relabel g16 PortBatch.g394 ([0, 1, 2, 5, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg394) (by decide)

def g14p3 : Rule (edge g14) :=
  labelled_rule g14 g16 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg16) (by exact @boundg2) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 10 :=
  by_window ([g14p2, g14p3] : List (Rule (edge g14))).get 10 4 0 (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 10 :=
  combine_pieces g13 g14 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    10 1 (by exact @boundg14) (by exact @boundg6) (by decide) (by decide)

def g3p7 : Rule (edge g3) :=
  labelled_rule g3 g8 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1]).get
    2 10 (by exact @boundg8) (by exact @boundg13) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 15 :=
  ScoreSeed.by_scores ([g3p2, g3p1, g3p0, g3p7] : List (Rule (edge g3))).get 15 7 9 (by decide) (PortOrder.turn_middle (D:=edge g3) (E:=edge g5) (by decide) middle0 (by decide))

theorem boundg4 : Universal (edge g4) 4 :=
  LeafCertificates.relabel g4 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg1 : Universal (edge g1) 15 :=
  combine_pieces g1 g3 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 4 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g0p7 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    15 0 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g17 : Edges 10 := [(2,1), (3,1), (4,1), (5,1), (6,0), (6,7), (8,6), (9,6)]

def g18 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

theorem boundg18 : Universal (edge g18) 8 :=
  LeafCertificates.relabel g18 PortBatch.g84 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg17 : Universal (edge g17) 12 :=
  combine_pieces g17 g18 g10 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 7 (by exact @boundg18) (by exact @boundg10) (by decide) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 10 2 2) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 10)⟩, .inl false, .inl true, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 10)⟩, .inr ⟨(false,true),(5 : Fin 10)⟩, .inr ⟨(false,true),(6 : Fin 10)⟩, .inr ⟨(false,true),(7 : Fin 10)⟩, .inr ⟨(false,true),(8 : Fin 10)⟩, .inr ⟨(false,true),(9 : Fin 10)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 10 2 2) (PortOrder.four 0 12 2 2) (PortOrder.four 0 12 12 14)
    (PortOrder.forests g2 g17 g8 g8) (PortOrder.four_bounds g2 g17 g8 g8 (by exact @boundg2) (by exact @boundg17) (by exact @boundg8) (by exact @boundg8))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g17 g8 g8) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed54r0t0e0 : Universal (edge g0) 29 :=
  PortOrder.by_crossing ([g0p7] : List (Rule (edge g0))).get ([a0] : List (PortOrder.Rule (edge g0))).get 29 14 (by decide) (by decide) (by decide)

theorem corner54r0t0e0 : Universal (PendantPivot.Growth (edge g0) 2 false 0 0) 29 :=
  ForestBudget.transport (E:=edge g0) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get),by decide⟩ (by decide) (by exact @fixed54r0t0e0)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCorners54
