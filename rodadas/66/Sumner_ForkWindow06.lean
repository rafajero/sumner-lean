import Sumner_EqualScore
import Sumner_PilotChildren12
import Sumner_PortCases15
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer05x02
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow06
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 17 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g1 : Edges 0 := []

def g2 : Edges 3 := []

def g3 : Edges 12 := [(0,4), (2,1), (3,1), (5,4), (6,4), (7,8), (9,7), (9,10), (9,11)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 3 :=
  LeafCertificates.relabel g2 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

def g4 : Edges 4 := [(0,1), (2,1), (3,1)]

def g5 : Edges 8 := [(1,0), (2,0), (3,4), (5,3), (5,6), (5,7)]

theorem boundg4 : Universal (edge g4) 6 :=
  LeafCertificates.relabel g4 DeferredCases.g6 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg5 : Universal (edge g5) 9 :=
  LeafCertificates.relabel g5 PureSites.g1557 ([6, 5, 7, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1557) (by decide)

theorem boundg3 : Universal (edge g3) 13 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g2 g3 g1) (PortOrder.four_bounds g1 g2 g3 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg3) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g3 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg0at32 : Universal (edge g0) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g0))).get ([a0] : List (PortOrder.Rule (edge g0))).get 32 16 (by decide) (by decide) (by decide)

theorem case0 : Universal (edge g0) 32 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg0at32) (by decide)

def g6 : Edges 18 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g7 : Edges 13 := [(0,4), (2,1), (3,1), (5,4), (6,4), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g8 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g9 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

def g10 : Edges 3 := [(1,0), (2,0)]

theorem boundg9 : Universal (edge g9) 8 :=
  LeafCertificates.relabel g9 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg10 : Universal (edge g10) 4 :=
  LeafCertificates.relabel g10 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg8 : Universal (edge g8) 10 :=
  combine_pieces g8 g9 g10 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 14 :=
  combine_pieces g7 g4 g8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg4) (by exact @boundg8) (by decide) (by decide)

noncomputable def a1roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g6) :=
  PortOrder.labelled g6 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g2 g7 g1) (PortOrder.four_bounds g1 g2 g7 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg7) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g7 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg6at34 : Universal (edge g6) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g6))).get ([a1] : List (PortOrder.Rule (edge g6))).get 34 17 (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g6) 34 :=
  LeafCertificates.relabel g6 g6 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg6at34) (by decide)

def g11 : Edges 16 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (13,12), (14,13), (15,13)]

def g12 : Edges 2 := []

def g13 : Edges 12 := [(0,5), (2,1), (3,1), (4,1), (6,5), (7,5), (9,8), (10,9), (11,9)]

theorem boundg12 : Universal (edge g12) 2 :=
  LeafCertificates.relabel g12 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg13 : Universal (edge g13) 13 :=
  LeafCertificates.relabel g13 SingleBranchCases.cf1caf74df9894487 ([8, 3, 4, 5, 6, 7, 9, 10, 11, 0, 1, 2]).get false (by decide) (by decide) (by exact @SingleBranchCases.c567ee556e13fa8aa) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g11) :=
  PortOrder.labelled g11 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g12 g13 g1) (PortOrder.four_bounds g1 g12 g13 g1 (by exact @boundg1) (by exact @boundg12) (by exact @boundg13) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g11.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g12 g13 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg11at30 : Universal (edge g11) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g11))).get ([a2] : List (PortOrder.Rule (edge g11))).get 30 15 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g11) 30 :=
  LeafCertificates.relabel g11 g11 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg11at30) (by decide)

def g14 : Edges 17 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g15 : Edges 13 := [(0,5), (2,1), (3,1), (4,1), (6,5), (7,5), (8,9), (10,8), (11,10), (12,10)]

def g16 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (7,6), (8,6)]

theorem boundg16 : Universal (edge g16) 10 :=
  LeafCertificates.relabel g16 PilotChildren.g462 ([3, 4, 5, 6, 0, 7, 1, 2, 8]).get true (by decide) (by decide) (by exact @PilotChildren.boundg462) (by decide)

theorem boundg15 : Universal (edge g15) 14 :=
  combine_pieces g15 g4 g16 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg4) (by exact @boundg16) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g14) :=
  PortOrder.labelled g14 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g12 g15 g1) (PortOrder.four_bounds g1 g12 g15 g1 (by exact @boundg1) (by exact @boundg12) (by exact @boundg15) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g14.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g12 g15 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg14at32 : Universal (edge g14) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g14))).get ([a3] : List (PortOrder.Rule (edge g14))).get 32 16 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g14) 32 :=
  LeafCertificates.relabel g14 g14 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg14at32) (by decide)

def g17 : Edges 18 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g18 : Edges 14 := [(0,5), (2,1), (3,1), (4,1), (6,5), (7,5), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g19 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g20 : Edges 4 := [(1,0), (2,0), (3,0)]

def g21 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg20 : Universal (edge g20) 6 :=
  LeafCertificates.relabel g20 g4 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg4) (by decide)

theorem boundg21 : Universal (edge g21) 8 :=
  LeafCertificates.relabel g21 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg19 : Universal (edge g19) 12 :=
  combine_pieces g19 g20 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg20) (by exact @boundg21) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 16 :=
  combine_pieces g18 g4 g19 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg4) (by exact @boundg19) (by decide) (by decide)

noncomputable def a4roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g17) :=
  PortOrder.labelled g17 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g12 g18 g1) (PortOrder.four_bounds g1 g12 g18 g1 (by exact @boundg1) (by exact @boundg12) (by exact @boundg18) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g17.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g12 g18 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg17at34 : Universal (edge g17) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g17))).get ([a4] : List (PortOrder.Rule (edge g17))).get 34 17 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g17) 34 :=
  LeafCertificates.relabel g17 g17 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg17at34) (by decide)

def g22 : Edges 16 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (13,12), (13,14), (13,15)]

theorem case5 : Universal (edge g22) 30 :=
  LeafCertificates.relabel g22 SingleBranchCases.ceb3c105be85a9db3 ([1, 0, 9, 10, 11, 12, 13, 14, 15, 2, 3, 4, 5, 6, 7, 8]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.c8bbc426328a5e165) (by decide)

def g23 : Edges 17 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g24 : Edges 13 := [(0,5), (2,1), (3,1), (4,1), (6,5), (7,5), (8,9), (10,8), (10,11), (10,12)]

def g25 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (6,7), (6,8)]

theorem boundg25 : Universal (edge g25) 11 :=
  LeafCertificates.relabel g25 PureSites.g1363 ([6, 5, 7, 8, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1363) (by decide)

theorem boundg24 : Universal (edge g24) 15 :=
  combine_pieces g24 g4 g25 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg4) (by exact @boundg25) (by decide) (by decide)

noncomputable def a5roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g23) :=
  PortOrder.labelled g23 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g12 g24 g1) (PortOrder.four_bounds g1 g12 g24 g1 (by exact @boundg1) (by exact @boundg12) (by exact @boundg24) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g23.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g12 g24 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg23at32 : Universal (edge g23) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g23))).get ([a5] : List (PortOrder.Rule (edge g23))).get 32 16 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g23) 32 :=
  LeafCertificates.relabel g23 g23 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg23at32) (by decide)

def g26 : Edges 18 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g27 : Edges 14 := [(0,5), (2,1), (3,1), (4,1), (6,5), (7,5), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g28 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg28 : Universal (edge g28) 12 :=
  combine_pieces g28 g20 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg20) (by exact @boundg9) (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 16 :=
  combine_pieces g27 g4 g28 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg4) (by exact @boundg28) (by decide) (by decide)

noncomputable def a6roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g26) :=
  PortOrder.labelled g26 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g12 g27 g1) (PortOrder.four_bounds g1 g12 g27 g1 (by exact @boundg1) (by exact @boundg12) (by exact @boundg27) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g26.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g12 g27 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg26at34 : Universal (edge g26) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g26))).get ([a6] : List (PortOrder.Rule (edge g26))).get 34 17 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g26) 34 :=
  LeafCertificates.relabel g26 g26 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg26at34) (by decide)

def g29 : Edges 16 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (13,12), (14,13), (15,13)]

def roottargetg29at30 : Rooting (rev (edge g29)) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 1, 6, 6, 0, 9, 9, 1, 12, 13, 13]).get,([1, 0, 1, 2, 2, 2, 1, 2, 2, 2, 3, 3, 1, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem targetg29at30 : Universal (edge g29) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g29) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg29at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case8 : Universal (edge g29) 30 :=
  LeafCertificates.relabel g29 g29 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg29at30) (by decide)

def g30 : Edges 17 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (12,13), (14,12), (15,14), (16,14)]

def roottargetg30at32 : Rooting (rev (edge g30)) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 1, 6, 6, 0, 9, 9, 1, 12, 12, 14, 14]).get,([1, 0, 1, 2, 2, 2, 1, 2, 2, 2, 3, 3, 1, 2, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem targetg30at32 : Universal (edge g30) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g30) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg30at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case9 : Universal (edge g30) 32 :=
  LeafCertificates.relabel g30 g30 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg30at32) (by decide)

def g31 : Edges 18 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g32 : Edges 13 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g33 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg33 : Universal (edge g33) 10 :=
  combine_pieces g33 g21 g10 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg21) (by exact @boundg10) (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 14 :=
  combine_pieces g32 g20 g33 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg20) (by exact @boundg33) (by decide) (by decide)

noncomputable def a7roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g31) :=
  PortOrder.labelled g31 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests g1 g10 g32 g1) (PortOrder.four_bounds g1 g10 g32 g1 (by exact @boundg1) (by exact @boundg10) (by exact @boundg32) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g31.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g10 g32 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g34 : Edges 13 := [(0,4), (2,1), (3,1), (5,4), (6,4), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg34 : Universal (edge g34) 14 :=
  LeafCertificates.relabel g34 g32 ([1, 4, 5, 6, 0, 2, 3, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg32) (by decide)

noncomputable def a8roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g31) :=
  PortOrder.labelled g31 (PortOrder.four 3 0 13 0) (PortOrder.four 3 0 14 0) (PortOrder.four 16 0 14 0)
    (PortOrder.forests g2 g1 g34 g1) (PortOrder.four_bounds g2 g1 g34 g1 (by exact @boundg2) (by exact @boundg1) (by exact @boundg34) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g31.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g1 g34 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg31at34 : Universal (edge g31) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g31))).get ([a7, a8] : List (PortOrder.Rule (edge g31))).get 34 17 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g31) 34 :=
  LeafCertificates.relabel g31 g31 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg31at34) (by decide)

def g35 : Edges 16 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (13,12), (13,14), (13,15)]

theorem case11 : Universal (edge g35) 30 :=
  LeafCertificates.relabel g35 SingleBranchCases.c40d7dbe591b672a4 ([1, 0, 9, 10, 11, 12, 13, 14, 15, 2, 3, 4, 5, 6, 7, 8]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.cbe6b1ec92caef21d) (by decide)

def g36 : Edges 17 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g37 : Edges 12 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,8), (9,7), (9,10), (9,11)]

theorem boundg37 : Universal (edge g37) 13 :=
  LeafCertificates.relabel g37 g3 ([4, 0, 5, 6, 1, 2, 3, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg3) (by decide)

noncomputable def a9roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g36) :=
  PortOrder.labelled g36 (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g1 g10 g37 g1) (PortOrder.four_bounds g1 g10 g37 g1 (by exact @boundg1) (by exact @boundg10) (by exact @boundg37) (by exact @boundg1))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g36.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g10 g37 g1) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a10roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g36) :=
  PortOrder.labelled g36 (PortOrder.four 3 0 12 0) (PortOrder.four 3 0 13 0) (PortOrder.four 15 0 13 0)
    (PortOrder.forests g2 g1 g3 g1) (PortOrder.four_bounds g2 g1 g3 g1 (by exact @boundg2) (by exact @boundg1) (by exact @boundg3) (by exact @boundg1))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g36.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g1 g3 g1) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg36at32 : Universal (edge g36) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g36))).get ([a9, a10] : List (PortOrder.Rule (edge g36))).get 32 16 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g36) 32 :=
  LeafCertificates.relabel g36 g36 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg36at32) (by decide)

def g38 : Edges 18 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g39 : Edges 13 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,8), (7,9), (10,7), (10,11), (10,12)]

theorem boundg39 : Universal (edge g39) 14 :=
  LeafCertificates.relabel g39 g7 ([4, 0, 5, 6, 1, 2, 3, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg7) (by decide)

noncomputable def a11roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g38) :=
  PortOrder.labelled g38 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests g1 g10 g39 g1) (PortOrder.four_bounds g1 g10 g39 g1 (by exact @boundg1) (by exact @boundg10) (by exact @boundg39) (by exact @boundg1))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g38.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g10 g39 g1) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a12roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g38) :=
  PortOrder.labelled g38 (PortOrder.four 3 0 13 0) (PortOrder.four 3 0 14 0) (PortOrder.four 16 0 14 0)
    (PortOrder.forests g2 g1 g7 g1) (PortOrder.four_bounds g2 g1 g7 g1 (by exact @boundg2) (by exact @boundg1) (by exact @boundg7) (by exact @boundg1))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g38.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g1 g7 g1) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg38at34 : Universal (edge g38) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g38))).get ([a11, a12] : List (PortOrder.Rule (edge g38))).get 34 17 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g38) 34 :=
  LeafCertificates.relabel g38 g38 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg38at34) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow06
