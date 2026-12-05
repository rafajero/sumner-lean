import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer03x03
import Sumner_PilotChildren23
import Sumner_PortCases01
import Sumner_PortCases04
import Sumner_PortCases15
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow12
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g1 : Edges 0 := []

def g2 : Edges 3 := [(1,0), (2,0)]

def g3 : Edges 13 := [(0,1), (3,2), (4,2), (5,2), (6,2), (7,1), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 4 :=
  LeafCertificates.relabel g2 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

def g4 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,5), (7,5)]

def g5 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g6 : Edges 4 := [(0,1)]

theorem boundg6 : Universal (edge g6) 4 :=
  LeafCertificates.relabel g6 DeferredCases.g81 ([3, 1, 0, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg81) (by decide)

def g4p2 : Rule (edge g4) :=
  labelled_rule g4 g2 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg2) (by exact @boundg6) (by decide) (by decide)

def g7 : Edges 2 := []

def g8 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg7 : Universal (edge g7) 2 :=
  LeafCertificates.relabel g7 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg8 : Universal (edge g8) 8 :=
  LeafCertificates.relabel g8 NearLeaf.g16 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

def g4p5 : Rule (edge g4) :=
  labelled_rule g4 g7 g8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 12 :=
  by_window ([g4p2, g4p5] : List (Rule (edge g4))).get 12 2 4 (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 8 :=
  LeafCertificates.relabel g5 DeferredCases.g20 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @DeferredCases.boundg20) (by decide)

theorem boundg3 : Universal (edge g3) 16 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests g1 g2 g3 g1) (PortOrder.four_bounds g1 g2 g3 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg3) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g3 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g9 : Edges 4 := []

def g10 : Edges 12 := [(0,1), (2,3), (4,3), (5,3), (6,1), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg9 : Universal (edge g9) 4 :=
  LeafCertificates.relabel g9 DeferredCases.g17 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg17) (by decide)

def g11 : Edges 4 := [(0,1), (2,1), (3,1)]

theorem boundg11 : Universal (edge g11) 6 :=
  LeafCertificates.relabel g11 DeferredCases.g6 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg10 : Universal (edge g10) 14 :=
  combine_pieces g10 g4 g11 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 6 (by exact @boundg4) (by exact @boundg11) (by decide) (by decide)

noncomputable def a1roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 4 0 12 0) (PortOrder.four 4 0 14 0) (PortOrder.four 16 0 14 0)
    (PortOrder.forests g9 g1 g10 g1) (PortOrder.four_bounds g9 g1 g10 g1 (by exact @boundg9) (by exact @boundg1) (by exact @boundg10) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g1 g10 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg0at34 : Universal (edge g0) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g0))).get ([a0, a1] : List (PortOrder.Rule (edge g0))).get 34 17 (by decide) (by decide) (by decide)

theorem case0 : Universal (edge g0) 34 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg0at34) (by decide)

def g12 : Edges 16 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (13,12), (13,14), (13,15)]

def g13 : Edges 11 := [(0,1), (3,2), (4,2), (5,2), (6,2), (7,1), (8,7), (8,9), (8,10)]

def g14 : Edges 6 := [(0,1), (2,1), (3,2), (3,4), (3,5)]

theorem boundg14 : Universal (edge g14) 8 :=
  LeafCertificates.relabel g14 PilotChildren.g862 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

theorem boundg13 : Universal (edge g13) 13 :=
  combine_pieces g13 g5 g14 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg5) (by exact @boundg14) (by decide) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g12) :=
  PortOrder.labelled g12 (PortOrder.four 0 3 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g2 g13 g1) (PortOrder.four_bounds g1 g2 g13 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg13) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g12.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g13 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g15 : Edges 10 := [(0,1), (2,3), (4,3), (5,3), (6,1), (7,6), (7,8), (7,9)]

theorem boundg15 : Universal (edge g15) 12 :=
  combine_pieces g15 g14 g11 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg14) (by exact @boundg11) (by decide) (by decide)

noncomputable def a3roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g12) :=
  PortOrder.labelled g12 (PortOrder.four 4 0 10 0) (PortOrder.four 4 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g9 g1 g15 g1) (PortOrder.four_bounds g9 g1 g15 g1 (by exact @boundg9) (by exact @boundg1) (by exact @boundg15) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g12.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g1 g15 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg12at30 : Universal (edge g12) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g12))).get ([a2, a3] : List (PortOrder.Rule (edge g12))).get 30 15 (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g12) 30 :=
  LeafCertificates.relabel g12 g12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg12at30) (by decide)

def g16 : Edges 17 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (14,12), (14,15), (14,16)]

def g17 : Edges 12 := [(0,1), (3,2), (4,2), (5,2), (6,2), (7,1), (7,8), (9,7), (9,10), (9,11)]

def g18 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (4,5), (4,6)]

def g19 : Edges 6 := [(0,1), (2,1), (2,3)]

theorem boundg19 : Universal (edge g19) 6 :=
  LeafCertificates.relabel g19 PortBatch.g15 ([5, 2, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg15) (by decide)

def g18p4 : Rule (edge g18) :=
  labelled_rule g18 g1 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg19) (by decide) (by decide)

def g20 : Edges 3 := [(0,1), (0,2)]

def g21 : Edges 3 := [(0,1)]

theorem boundg20 : Universal (edge g20) 4 :=
  LeafCertificates.relabel g20 g2 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg2) (by decide)

theorem boundg21 : Universal (edge g21) 3 :=
  LeafCertificates.relabel g21 DeferredCases.g82 ([2, 0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg82) (by decide)

def g18p2 : Rule (edge g18) :=
  labelled_rule g18 g20 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg20) (by exact @boundg21) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 10 :=
  by_window ([g18p4, g18p2] : List (Rule (edge g18))).get 10 0 3 (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 15 :=
  combine_pieces g17 g18 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg18) (by exact @boundg5) (by decide) (by decide)

noncomputable def a4roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g16) :=
  PortOrder.labelled g16 (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests g1 g2 g17 g1) (PortOrder.four_bounds g1 g2 g17 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg17) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g16.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g17 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g22 : Edges 11 := [(0,1), (2,3), (4,3), (5,3), (6,1), (6,7), (8,6), (8,9), (8,10)]

theorem boundg22 : Universal (edge g22) 13 :=
  combine_pieces g22 g18 g11 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg18) (by exact @boundg11) (by decide) (by decide)

noncomputable def a5roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g16) :=
  PortOrder.labelled g16 (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 13 0) (PortOrder.four 15 0 13 0)
    (PortOrder.forests g9 g1 g22 g1) (PortOrder.four_bounds g9 g1 g22 g1 (by exact @boundg9) (by exact @boundg1) (by exact @boundg22) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g16.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g1 g22 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg16at32 : Universal (edge g16) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g16))).get ([a4, a5] : List (PortOrder.Rule (edge g16))).get 32 16 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g16) 32 :=
  LeafCertificates.relabel g16 g16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg16at32) (by decide)

def g23 : Edges 18 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g24 : Edges 13 := [(0,1), (3,2), (4,2), (5,2), (6,2), (7,1), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g25 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (5,6), (5,7)]

def g25p2 : Rule (edge g25) :=
  labelled_rule g25 g20 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg20) (by exact @boundg6) (by decide) (by decide)

def g26 : Edges 7 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg26 : Universal (edge g26) 8 :=
  LeafCertificates.relabel g26 PendantCases.g889 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg889) (by decide)

def g25p5 : Rule (edge g25) :=
  labelled_rule g25 g1 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg26) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 12 :=
  by_window ([g25p2, g25p5] : List (Rule (edge g25))).get 12 0 4 (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 16 :=
  combine_pieces g24 g25 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg25) (by exact @boundg5) (by decide) (by decide)

noncomputable def a6roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g23) :=
  PortOrder.labelled g23 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests g1 g2 g24 g1) (PortOrder.four_bounds g1 g2 g24 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg24) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g23.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g24 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g27 : Edges 12 := [(0,1), (2,3), (4,3), (5,3), (6,1), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg27 : Universal (edge g27) 14 :=
  combine_pieces g27 g25 g11 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 6 (by exact @boundg25) (by exact @boundg11) (by decide) (by decide)

noncomputable def a7roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g23) :=
  PortOrder.labelled g23 (PortOrder.four 4 0 12 0) (PortOrder.four 4 0 14 0) (PortOrder.four 16 0 14 0)
    (PortOrder.forests g9 g1 g27 g1) (PortOrder.four_bounds g9 g1 g27 g1 (by exact @boundg9) (by exact @boundg1) (by exact @boundg27) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g23.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g1 g27 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg23at34 : Universal (edge g23) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g23))).get ([a6, a7] : List (PortOrder.Rule (edge g23))).get 34 17 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g23) 34 :=
  LeafCertificates.relabel g23 g23 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg23at34) (by decide)

def g28 : Edges 16 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (13,12), (14,13), (15,13)]

def g29 : Edges 10 := [(0,1), (3,2), (3,4), (3,5), (6,1), (7,6), (8,7), (9,7)]

def g30 : Edges 6 := [(0,1), (2,1), (3,2), (4,3), (5,3)]

def g31 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg30 : Universal (edge g30) 8 :=
  LeafCertificates.relabel g30 SingleBranchCases.c799c2a9c2039b151 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @SingleBranchCases.cb2d8d0798cef3c69) (by decide)

theorem boundg31 : Universal (edge g31) 6 :=
  LeafCertificates.relabel g31 g11 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg11) (by decide)

theorem boundg29 : Universal (edge g29) 12 :=
  combine_pieces g29 g30 g31 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg30) (by exact @boundg31) (by decide) (by decide)

noncomputable def a8roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g28) :=
  PortOrder.labelled g28 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g9 g29 g1) (PortOrder.four_bounds g1 g9 g29 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg29) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g28.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g29 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg28at30 : Universal (edge g28) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g28))).get ([a8] : List (PortOrder.Rule (edge g28))).get 30 15 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g28) 30 :=
  LeafCertificates.relabel g28 g28 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg28at30) (by decide)

def g32 : Edges 17 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (14,12), (15,14), (16,14)]

def g33 : Edges 11 := [(0,1), (3,2), (3,4), (3,5), (6,1), (6,7), (8,6), (9,8), (10,8)]

def g34 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (5,4), (6,4)]

theorem boundg34 : Universal (edge g34) 8 :=
  LeafCertificates.relabel g34 SingleBranchCases.c927cb0b667b04fdf ([3, 2, 0, 1, 4, 5, 6]).get false (by decide) (by decide) (by exact @SingleBranchCases.cdff3f0aed8129e77) (by decide)

theorem boundg33 : Universal (edge g33) 12 :=
  combine_pieces g33 g31 g34 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg31) (by exact @boundg34) (by decide) (by decide)

noncomputable def a9roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g32) :=
  PortOrder.labelled g32 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g1 g9 g33 g1) (PortOrder.four_bounds g1 g9 g33 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg33) (by exact @boundg1))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g32.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g33 g1) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg32at32 : Universal (edge g32) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g32))).get ([a9] : List (PortOrder.Rule (edge g32))).get 32 16 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g32) 32 :=
  LeafCertificates.relabel g32 g32 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg32at32) (by decide)

def g35 : Edges 18 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g36 : Edges 12 := [(0,1), (3,2), (3,4), (3,5), (6,1), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg36 : Universal (edge g36) 14 :=
  combine_pieces g36 g4 g31 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 6 (by exact @boundg4) (by exact @boundg31) (by decide) (by decide)

noncomputable def a10roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g35) :=
  PortOrder.labelled g35 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g9 g36 g1) (PortOrder.four_bounds g1 g9 g36 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg36) (by exact @boundg1))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g35.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g36 g1) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg35at34 : Universal (edge g35) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g35))).get ([a10] : List (PortOrder.Rule (edge g35))).get 34 17 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g35) 34 :=
  LeafCertificates.relabel g35 g35 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg35at34) (by decide)

def g37 : Edges 19 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g38 : Edges 13 := [(0,1), (3,2), (3,4), (3,5), (6,1), (6,7), (6,8), (6,9), (10,6), (11,10), (12,10)]

def g39 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,2), (7,6), (8,6)]

def g40 : Edges 5 := [(0,1)]

theorem boundg40 : Universal (edge g40) 5 :=
  LeafCertificates.relabel g40 DeferredCases.g96 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg96) (by decide)

def g39p2 : Rule (edge g39) :=
  labelled_rule g39 g2 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg2) (by exact @boundg40) (by decide) (by decide)

def g41 : Edges 6 := [(0,1), (2,1), (2,3), (2,4), (2,5)]

theorem boundg41 : Universal (edge g41) 10 :=
  LeafCertificates.relabel g41 NearLeaf.g21 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @NearLeaf.boundg21) (by decide)

def g39p6 : Rule (edge g39) :=
  labelled_rule g39 g7 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg7) (by exact @boundg41) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 14 :=
  by_window ([g39p2, g39p6] : List (Rule (edge g39))).get 14 2 5 (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 15 :=
  combine_pieces g38 g39 g31 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @boundg39) (by exact @boundg31) (by decide) (by decide)

noncomputable def a11roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g37) :=
  PortOrder.labelled g37 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests g1 g9 g38 g1) (PortOrder.four_bounds g1 g9 g38 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg38) (by exact @boundg1))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g37.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g38 g1) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg37at36 : Universal (edge g37) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g37))).get ([a11] : List (PortOrder.Rule (edge g37))).get 36 18 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g37) 36 :=
  LeafCertificates.relabel g37 g37 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg37at36) (by decide)

def g42 : Edges 16 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (13,12), (13,14), (13,15)]

def g43 : Edges 10 := [(0,1), (3,2), (3,4), (3,5), (6,1), (7,6), (7,8), (7,9)]

theorem boundg43 : Universal (edge g43) 12 :=
  LeafCertificates.relabel g43 SingleBranchCases.c7b9a91b3ed185f58 ([2, 1, 4, 3, 5, 6, 7, 0, 8, 9]).get false (by decide) (by decide) (by exact @SingleBranchCases.c2af4b64d9fd99651) (by decide)

noncomputable def a12roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g42) :=
  PortOrder.labelled g42 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g9 g43 g1) (PortOrder.four_bounds g1 g9 g43 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg43) (by exact @boundg1))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g42.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g43 g1) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg42at30 : Universal (edge g42) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g42))).get ([a12] : List (PortOrder.Rule (edge g42))).get 30 15 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g42) 30 :=
  LeafCertificates.relabel g42 g42 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg42at30) (by decide)

def g44 : Edges 17 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (14,12), (14,15), (14,16)]

def g45 : Edges 11 := [(0,1), (3,2), (3,4), (3,5), (6,1), (6,7), (8,6), (8,9), (8,10)]

theorem boundg45 : Universal (edge g45) 13 :=
  combine_pieces g45 g18 g31 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg18) (by exact @boundg31) (by decide) (by decide)

noncomputable def a13roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g44) :=
  PortOrder.labelled g44 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g9 g45 g1) (PortOrder.four_bounds g1 g9 g45 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg45) (by exact @boundg1))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g44.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g45 g1) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg44at32 : Universal (edge g44) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g44))).get ([a13] : List (PortOrder.Rule (edge g44))).get 32 16 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g44) 32 :=
  LeafCertificates.relabel g44 g44 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg44at32) (by decide)

def g46 : Edges 18 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g47 : Edges 12 := [(0,1), (3,2), (3,4), (3,5), (6,1), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg47 : Universal (edge g47) 14 :=
  combine_pieces g47 g25 g31 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 6 (by exact @boundg25) (by exact @boundg31) (by decide) (by decide)

noncomputable def a14roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a14 : PortOrder.Rule (edge g46) :=
  PortOrder.labelled g46 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g9 g47 g1) (PortOrder.four_bounds g1 g9 g47 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg47) (by exact @boundg1))
    a14roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g46.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g47 g1) p)) (a14roles e.1) (a14roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg46at34 : Universal (edge g46) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g46))).get ([a14] : List (PortOrder.Rule (edge g46))).get 34 17 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g46) 34 :=
  LeafCertificates.relabel g46 g46 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg46at34) (by decide)

def g48 : Edges 19 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g49 : Edges 13 := [(0,1), (3,2), (3,4), (3,5), (6,1), (6,7), (6,8), (6,9), (10,6), (10,11), (10,12)]

def g50 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,2), (6,7), (6,8)]

def g50p2 : Rule (edge g50) :=
  labelled_rule g50 g20 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg20) (by exact @boundg40) (by decide) (by decide)

def g51 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (2,5)]

theorem boundg51 : Universal (edge g51) 10 :=
  LeafCertificates.relabel g51 SingleBranchCases.c5558f43bd6e26bd7 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @SingleBranchCases.cf733e81921d71fd7) (by decide)

def g50p6 : Rule (edge g50) :=
  labelled_rule g50 g1 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg51) (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 14 :=
  by_window ([g50p2, g50p6] : List (Rule (edge g50))).get 14 0 5 (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 15 :=
  combine_pieces g49 g50 g31 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @boundg50) (by exact @boundg31) (by decide) (by decide)

noncomputable def a15roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a15 : PortOrder.Rule (edge g48) :=
  PortOrder.labelled g48 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests g1 g9 g49 g1) (PortOrder.four_bounds g1 g9 g49 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg49) (by exact @boundg1))
    a15roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g48.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g49 g1) p)) (a15roles e.1) (a15roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg48at36 : Universal (edge g48) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g48))).get ([a15] : List (PortOrder.Rule (edge g48))).get 36 18 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g48) 36 :=
  LeafCertificates.relabel g48 g48 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg48at36) (by decide)

def g52 : Edges 16 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (13,12), (14,13), (15,13)]

def g53 : Edges 15 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (12,11), (13,12), (14,12)]

def g54 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g55 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg54 : Universal (edge g54) 14 :=
  LeafCertificates.relabel g54 SingleBranchCases.cc531cd430a192b5d ([1, 0, 6, 7, 8, 2, 3, 4, 5, 9]).get false (by decide) (by decide) (by exact @SingleBranchCases.cb600129dadb8cf53) (by decide)

theorem boundg55 : Universal (edge g55) 6 :=
  LeafCertificates.relabel g55 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg53 : Universal (edge g53) 16 :=
  combine_pieces g53 g54 g55 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4]).get
    14 6 (by exact @boundg54) (by exact @boundg55) (by decide) (by decide)

def g52p1 : Rule (edge g52) :=
  labelled_rule g52 g1 g53 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg53) (by decide) (by decide)

noncomputable def a16roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a16 : PortOrder.Rule (edge g52) :=
  PortOrder.labelled g52 (PortOrder.four 4 0 10 0) (PortOrder.four 4 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g9 g1 g29 g1) (PortOrder.four_bounds g9 g1 g29 g1 (by exact @boundg9) (by exact @boundg1) (by exact @boundg29) (by exact @boundg1))
    a16roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g52.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g1 g29 g1) p)) (a16roles e.1) (a16roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg52at30 : Universal (edge g52) 30 :=
  PortOrder.by_crossing ([g52p1] : List (Rule (edge g52))).get ([a16] : List (PortOrder.Rule (edge g52))).get 30 15 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g52) 30 :=
  LeafCertificates.relabel g52 g52 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg52at30) (by decide)

def g56 : Edges 17 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (14,12), (15,14), (16,14)]

def targetg56at32grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g57 : Edges 1 := []

theorem boundg57 : Universal (edge g57) 1 :=
  LeafCertificates.relabel g57 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

theorem targetg56at32mid : PortOrder.Middle (edge g56) 32 15 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g56) targetg56at32grade 32 15 17 {7}
    [(0,7,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (1,0,false,0), (3,0,false,0), (2,1,true,0), (4,3,false,0), (12,2,false,0), (5,4,true,0), (6,4,true,0), (14,12,false,0), (15,14,false,0), (16,14,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g56) (edge g57) targetg56at32grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg57) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g58 : Edges 16 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (14,13), (15,13)]

theorem boundg58 : Universal (edge g58) 17 :=
  combine_pieces g58 g5 g33 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg5) (by exact @boundg33) (by decide) (by decide)

def g56p0 : Rule (edge g56) :=
  labelled_rule g56 g58 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg58) (by exact @boundg1) (by decide) (by decide)

def g59 : Edges 16 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g60 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

theorem boundg60 : Universal (edge g60) 8 :=
  LeafCertificates.relabel g60 PortBatch.g847 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg59 : Universal (edge g59) 18 :=
  combine_pieces g59 g54 g60 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 8 (by exact @boundg54) (by exact @boundg60) (by decide) (by decide)

def g56p1 : Rule (edge g56) :=
  labelled_rule g56 g1 g59 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg59) (by decide) (by decide)

theorem targetg56at32 : Universal (edge g56) 32 :=
  ScoreSeed.by_scores ([g56p0, g56p1] : List (Rule (edge g56))).get 32 15 17 (by decide) targetg56at32mid

theorem case13 : Universal (edge g56) 32 :=
  LeafCertificates.relabel g56 g56 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg56at32) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow12
