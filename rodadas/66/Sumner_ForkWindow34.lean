import Sumner_EqualScore
import Sumner_PilotChildren12
import Sumner_PilotChildren19
import Sumner_PilotChildren22
import Sumner_PilotChildren27
import Sumner_PortCases15
import Sumner_PortPilotPieces
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer05x02
import Sumner_PureSitesLayer07x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow34
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,0), (13,12), (14,13), (15,13)]

def g1 : Edges 0 := []

def g2 : Edges 3 := []

def g3 : Edges 11 := [(1,0), (2,0), (3,0), (5,4), (6,4), (8,7), (9,8), (10,8)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 3 :=
  LeafCertificates.relabel g2 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

def g4 : Edges 4 := [(1,0), (2,0), (3,0)]

def g5 : Edges 7 := [(1,0), (2,0), (4,3), (5,4), (6,4)]

theorem boundg4 : Universal (edge g4) 6 :=
  LeafCertificates.relabel g4 DeferredCases.g6 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg5 : Universal (edge g5) 8 :=
  LeafCertificates.relabel g5 PilotChildren.g1040 ([5, 0, 6, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PilotChildren.boundg1040) (by decide)

theorem boundg3 : Universal (edge g3) 12 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g2 g3 g1) (PortOrder.four_bounds g1 g2 g3 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg3) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g3 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg0at30 : Universal (edge g0) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g0))).get ([a0] : List (PortOrder.Rule (edge g0))).get 30 15 (by decide) (by decide) (by decide)

theorem case0 : Universal (edge g0) 30 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg0at30) (by decide)

def g6 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g7 : Edges 12 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,8), (9,7), (10,9), (11,9)]

def g8 : Edges 8 := [(1,0), (2,0), (3,4), (5,3), (6,5), (7,5)]

theorem boundg8 : Universal (edge g8) 9 :=
  LeafCertificates.relabel g8 PureSites.g1637 ([6, 5, 7, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1637) (by decide)

theorem boundg7 : Universal (edge g7) 13 :=
  combine_pieces g7 g4 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg4) (by exact @boundg8) (by decide) (by decide)

noncomputable def a1roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g6) :=
  PortOrder.labelled g6 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g2 g7 g1) (PortOrder.four_bounds g1 g2 g7 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg7) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g7 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg6at32 : Universal (edge g6) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g6))).get ([a1] : List (PortOrder.Rule (edge g6))).get 32 16 (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g6) 32 :=
  LeafCertificates.relabel g6 g6 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg6at32) (by decide)

def g9 : Edges 18 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g10 : Edges 13 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g11 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g12 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

def g13 : Edges 3 := [(1,0), (2,0)]

theorem boundg12 : Universal (edge g12) 8 :=
  LeafCertificates.relabel g12 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg13 : Universal (edge g13) 4 :=
  LeafCertificates.relabel g13 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg11 : Universal (edge g11) 10 :=
  combine_pieces g11 g12 g13 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg12) (by exact @boundg13) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 14 :=
  combine_pieces g10 g4 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg4) (by exact @boundg11) (by decide) (by decide)

noncomputable def a2roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g9) :=
  PortOrder.labelled g9 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g2 g10 g1) (PortOrder.four_bounds g1 g2 g10 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg10) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g10 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg9at34 : Universal (edge g9) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g9))).get ([a2] : List (PortOrder.Rule (edge g9))).get 34 17 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g9) 34 :=
  LeafCertificates.relabel g9 g9 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg9at34) (by decide)

def g14 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,0), (13,12), (13,14), (13,15)]

theorem case3 : Universal (edge g14) 30 :=
  LeafCertificates.relabel g14 SingleBranchCases.ca925825b7c928a1f ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.c313e385a6dbee31f) (by decide)

def g15 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g16 : Edges 12 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,8), (9,7), (9,10), (9,11)]

def g17 : Edges 8 := [(1,0), (2,0), (3,4), (5,3), (5,6), (5,7)]

theorem boundg17 : Universal (edge g17) 9 :=
  LeafCertificates.relabel g17 PureSites.g1557 ([6, 5, 7, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1557) (by decide)

theorem boundg16 : Universal (edge g16) 13 :=
  combine_pieces g16 g4 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg4) (by exact @boundg17) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g15) :=
  PortOrder.labelled g15 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g2 g16 g1) (PortOrder.four_bounds g1 g2 g16 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg16) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g15.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g16 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg15at32 : Universal (edge g15) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g15))).get ([a3] : List (PortOrder.Rule (edge g15))).get 32 16 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g15) 32 :=
  LeafCertificates.relabel g15 g15 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg15at32) (by decide)

def g18 : Edges 18 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g19 : Edges 13 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g20 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g21 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg21 : Universal (edge g21) 8 :=
  LeafCertificates.relabel g21 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg20 : Universal (edge g20) 10 :=
  combine_pieces g20 g21 g13 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg21) (by exact @boundg13) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 14 :=
  combine_pieces g19 g4 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg4) (by exact @boundg20) (by decide) (by decide)

noncomputable def a4roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g18) :=
  PortOrder.labelled g18 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g2 g19 g1) (PortOrder.four_bounds g1 g2 g19 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg19) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g18.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g19 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg18at34 : Universal (edge g18) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g18))).get ([a4] : List (PortOrder.Rule (edge g18))).get 34 17 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g18) 34 :=
  LeafCertificates.relabel g18 g18 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg18at34) (by decide)

def g22 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,0), (13,12), (14,13), (15,13)]

def g23 : Edges 2 := []

def g24 : Edges 12 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (9,8), (10,9), (11,9)]

theorem boundg23 : Universal (edge g23) 2 :=
  LeafCertificates.relabel g23 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg24 : Universal (edge g24) 13 :=
  LeafCertificates.relabel g24 SingleBranchCases.cf1caf74df9894487 ([3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2]).get false (by decide) (by decide) (by exact @SingleBranchCases.c567ee556e13fa8aa) (by decide)

noncomputable def a5roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g22) :=
  PortOrder.labelled g22 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g23 g24 g1) (PortOrder.four_bounds g1 g23 g24 g1 (by exact @boundg1) (by exact @boundg23) (by exact @boundg24) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g22.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g23 g24 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg22at30 : Universal (edge g22) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g22))).get ([a5] : List (PortOrder.Rule (edge g22))).get 30 15 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g22) 30 :=
  LeafCertificates.relabel g22 g22 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg22at30) (by decide)

def g25 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g26 : Edges 13 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (10,8), (11,10), (12,10)]

def g27 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (7,6), (8,6)]

theorem boundg27 : Universal (edge g27) 10 :=
  LeafCertificates.relabel g27 PilotChildren.g462 ([3, 4, 5, 6, 0, 7, 1, 2, 8]).get true (by decide) (by decide) (by exact @PilotChildren.boundg462) (by decide)

theorem boundg26 : Universal (edge g26) 14 :=
  combine_pieces g26 g4 g27 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg4) (by exact @boundg27) (by decide) (by decide)

noncomputable def a6roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g25) :=
  PortOrder.labelled g25 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g23 g26 g1) (PortOrder.four_bounds g1 g23 g26 g1 (by exact @boundg1) (by exact @boundg23) (by exact @boundg26) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g25.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g23 g26 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg25at32 : Universal (edge g25) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g25))).get ([a6] : List (PortOrder.Rule (edge g25))).get 32 16 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g25) 32 :=
  LeafCertificates.relabel g25 g25 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg25at32) (by decide)

def g28 : Edges 18 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g29 : Edges 14 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g30 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

theorem boundg30 : Universal (edge g30) 12 :=
  combine_pieces g30 g4 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg4) (by exact @boundg12) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 16 :=
  combine_pieces g29 g4 g30 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg4) (by exact @boundg30) (by decide) (by decide)

noncomputable def a7roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g28) :=
  PortOrder.labelled g28 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g23 g29 g1) (PortOrder.four_bounds g1 g23 g29 g1 (by exact @boundg1) (by exact @boundg23) (by exact @boundg29) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g28.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g23 g29 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg28at34 : Universal (edge g28) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g28))).get ([a7] : List (PortOrder.Rule (edge g28))).get 34 17 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g28) 34 :=
  LeafCertificates.relabel g28 g28 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg28at34) (by decide)

def g31 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,0), (13,12), (13,14), (13,15)]

theorem case9 : Universal (edge g31) 30 :=
  LeafCertificates.relabel g31 SingleBranchCases.c457b5b1d416396f5 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.c4eb29617b8f1976e) (by decide)

def g32 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g33 : Edges 13 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (10,8), (10,11), (10,12)]

def g34 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (6,7), (6,8)]

theorem boundg34 : Universal (edge g34) 11 :=
  LeafCertificates.relabel g34 PureSites.g1363 ([6, 5, 7, 8, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1363) (by decide)

theorem boundg33 : Universal (edge g33) 15 :=
  combine_pieces g33 g4 g34 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg4) (by exact @boundg34) (by decide) (by decide)

noncomputable def a8roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g32) :=
  PortOrder.labelled g32 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g23 g33 g1) (PortOrder.four_bounds g1 g23 g33 g1 (by exact @boundg1) (by exact @boundg23) (by exact @boundg33) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g32.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g23 g33 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg32at32 : Universal (edge g32) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g32))).get ([a8] : List (PortOrder.Rule (edge g32))).get 32 16 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g32) 32 :=
  LeafCertificates.relabel g32 g32 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg32at32) (by decide)

def g35 : Edges 18 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g36 : Edges 14 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g37 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg37 : Universal (edge g37) 12 :=
  combine_pieces g37 g4 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg4) (by exact @boundg21) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 16 :=
  combine_pieces g36 g4 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg4) (by exact @boundg37) (by decide) (by decide)

noncomputable def a9roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g35) :=
  PortOrder.labelled g35 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g23 g36 g1) (PortOrder.four_bounds g1 g23 g36 g1 (by exact @boundg1) (by exact @boundg23) (by exact @boundg36) (by exact @boundg1))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g35.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g23 g36 g1) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg35at34 : Universal (edge g35) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g35))).get ([a9] : List (PortOrder.Rule (edge g35))).get 34 17 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g35) 34 :=
  LeafCertificates.relabel g35 g35 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg35at34) (by decide)

def g38 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (7,10), (11,0), (12,11), (13,12), (14,13), (15,13)]

def g39 : Edges 11 := [(1,0), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7), (9,8), (10,8)]

def g40 : Edges 7 := [(1,0), (2,0), (3,2), (4,3), (5,4), (6,4)]

def g41 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg40 : Universal (edge g40) 9 :=
  LeafCertificates.relabel g40 PureSites.g1385 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1385) (by decide)

theorem boundg41 : Universal (edge g41) 6 :=
  LeafCertificates.relabel g41 g4 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg4) (by decide)

theorem boundg39 : Universal (edge g39) 13 :=
  combine_pieces g39 g40 g41 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 6 (by exact @boundg40) (by exact @boundg41) (by decide) (by decide)

noncomputable def a10roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g38) :=
  PortOrder.labelled g38 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g2 g39 g1) (PortOrder.four_bounds g1 g2 g39 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg39) (by exact @boundg1))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g38.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g39 g1) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg38at30 : Universal (edge g38) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g38))).get ([a10] : List (PortOrder.Rule (edge g38))).get 30 15 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g38) 30 :=
  LeafCertificates.relabel g38 g38 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg38at30) (by decide)

def g42 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (7,10), (11,0), (12,11), (12,13), (14,12), (15,14), (16,14)]

def g43 : Edges 12 := [(1,0), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (9,7), (10,9), (11,9)]

def g44 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (5,3), (6,5), (7,5)]

def g45 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg45 : Universal (edge g45) 5 :=
  LeafCertificates.relabel g45 PilotChildren.g854 ([3, 4, 0, 1, 2]).get false (by decide) (by decide) (by exact @PilotChildren.boundg854) (by decide)

def g44p5 : Rule (edge g44) :=
  labelled_rule g44 g23 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg23) (by exact @boundg45) (by decide) (by decide)

def g46 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,4), (6,4)]

def g47 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg47 : Universal (edge g47) 4 :=
  LeafCertificates.relabel g47 PortPilot.g29 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g46p4 : Rule (edge g46) :=
  labelled_rule g46 g23 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg23) (by exact @boundg47) (by decide) (by decide)

def g48 : Edges 6 := [(1,0), (2,1), (2,3), (4,2), (5,4)]

theorem boundg48 : Universal (edge g48) 6 :=
  LeafCertificates.relabel g48 PilotChildren.g727 ([4, 0, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PilotChildren.boundg727) (by decide)

def g46p5 : Rule (edge g46) :=
  labelled_rule g46 g1 g48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg48) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 8 :=
  by_window ([g46p4, g46p5] : List (Rule (edge g46))).get 8 0 4 (by decide) (by decide)

def g44p1 : Rule (edge g44) :=
  labelled_rule g44 g1 g46 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg46) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 10 :=
  by_window ([g44p5, g44p1] : List (Rule (edge g44))).get 10 0 5 (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 14 :=
  combine_pieces g43 g44 g41 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 6 (by exact @boundg44) (by exact @boundg41) (by decide) (by decide)

noncomputable def a11roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g42) :=
  PortOrder.labelled g42 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g2 g43 g1) (PortOrder.four_bounds g1 g2 g43 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg43) (by exact @boundg1))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g42.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g43 g1) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg42at32 : Universal (edge g42) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g42))).get ([a11] : List (PortOrder.Rule (edge g42))).get 32 16 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g42) 32 :=
  LeafCertificates.relabel g42 g42 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg42at32) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow34
