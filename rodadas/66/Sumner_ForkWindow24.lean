import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren02
import Sumner_PortCases06
import Sumner_PortCases15
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer05x02
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow24
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g1 : Edges 0 := []

def g2 : Edges 2 := []

def g3 : Edges 14 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (8,10), (11,8), (11,12), (11,13)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 2 :=
  LeafCertificates.relabel g2 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

def g4 : Edges 4 := [(0,1), (2,1), (3,1)]

def g5 : Edges 10 := [(1,0), (1,2), (1,3), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg4 : Universal (edge g4) 6 :=
  LeafCertificates.relabel g4 DeferredCases.g6 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

def g6 : Edges 4 := [(1,0), (1,2), (1,3)]

def g7 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg6 : Universal (edge g6) 6 :=
  LeafCertificates.relabel g6 g4 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg4) (by decide)

theorem boundg7 : Universal (edge g7) 8 :=
  LeafCertificates.relabel g7 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg5 : Universal (edge g5) 12 :=
  combine_pieces g5 g6 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 16 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g2 g3 g1) (PortOrder.four_bounds g1 g2 g3 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg3) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g3 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg0at34 : Universal (edge g0) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g0))).get ([a0] : List (PortOrder.Rule (edge g0))).get 34 17 (by decide) (by decide) (by decide)

theorem case0 : Universal (edge g0) 34 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg0at34) (by decide)

def g8 : Edges 19 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g9 : Edges 15 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (8,10), (8,11), (12,8), (12,13), (12,14)]

def g10 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

def g11 : Edges 8 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7)]

theorem boundg10 : Universal (edge g10) 10 :=
  LeafCertificates.relabel g10 PendantCases.g648 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg11 : Universal (edge g11) 10 :=
  LeafCertificates.relabel g11 PureSites.g1989 ([4, 5, 6, 7, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg1989) (by decide)

theorem boundg9 : Universal (edge g9) 17 :=
  combine_pieces g9 g10 g11 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

noncomputable def a1roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g8) :=
  PortOrder.labelled g8 (PortOrder.four 0 2 15 0) (PortOrder.four 0 2 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g1 g2 g9 g1) (PortOrder.four_bounds g1 g2 g9 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg9) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g9 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg8at36 : Universal (edge g8) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g8))).get ([a1] : List (PortOrder.Rule (edge g8))).get 36 18 (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g8) 36 :=
  LeafCertificates.relabel g8 g8 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg8at36) (by decide)

def g12 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (13,12), (14,13), (15,13)]

def g13 : Edges 3 := [(1,0), (2,0)]

def g14 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (6,4), (8,7), (9,8), (10,8)]

theorem boundg13 : Universal (edge g13) 4 :=
  LeafCertificates.relabel g13 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg14 : Universal (edge g14) 12 :=
  LeafCertificates.relabel g14 SingleBranchCases.cb5e7a8cc37fe2eb0 ([3, 2, 4, 5, 6, 7, 8, 1, 0, 9, 10]).get true (by decide) (by decide) (by exact @SingleBranchCases.c226284660dbb9cbb) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g12) :=
  PortOrder.labelled g12 (PortOrder.four 0 3 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g1 g13 g14 g1) (PortOrder.four_bounds g1 g13 g14 g1 (by exact @boundg1) (by exact @boundg13) (by exact @boundg14) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g12.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g13 g14 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g15 : Edges 12 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (10,9), (11,9)]

theorem boundg15 : Universal (edge g15) 13 :=
  LeafCertificates.relabel g15 SingleBranchCases.c56badc2c619df6ed ([5, 4, 6, 7, 0, 8, 9, 10, 11, 1, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.cecb7285ce531ad4d) (by decide)

noncomputable def a3roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g12) :=
  PortOrder.labelled g12 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 13 0) (PortOrder.four 14 0 13 0)
    (PortOrder.forests g2 g1 g15 g1) (PortOrder.four_bounds g2 g1 g15 g1 (by exact @boundg2) (by exact @boundg1) (by exact @boundg15) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g12.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g1 g15 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg12at30 : Universal (edge g12) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g12))).get ([a2, a3] : List (PortOrder.Rule (edge g12))).get 30 15 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g12) 30 :=
  LeafCertificates.relabel g12 g12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg12at30) (by decide)

def g16 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g17 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,8), (9,7), (10,9), (11,9)]

def g18 : Edges 8 := [(1,0), (2,0), (3,4), (5,3), (6,5), (7,5)]

theorem boundg18 : Universal (edge g18) 9 :=
  LeafCertificates.relabel g18 PureSites.g1637 ([6, 5, 7, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1637) (by decide)

theorem boundg17 : Universal (edge g17) 13 :=
  combine_pieces g17 g6 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg6) (by exact @boundg18) (by decide) (by decide)

noncomputable def a4roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g16) :=
  PortOrder.labelled g16 (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g1 g13 g17 g1) (PortOrder.four_bounds g1 g13 g17 g1 (by exact @boundg1) (by exact @boundg13) (by exact @boundg17) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g16.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g13 g17 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g19 : Edges 13 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (10,8), (11,10), (12,10)]

def g20 : Edges 9 := [(1,0), (1,2), (1,3), (4,5), (6,4), (7,6), (8,6)]

theorem boundg20 : Universal (edge g20) 10 :=
  LeafCertificates.relabel g20 PortBatch.g341 ([4, 3, 5, 6, 1, 2, 0, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg341) (by decide)

theorem boundg19 : Universal (edge g19) 14 :=
  combine_pieces g19 g4 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg4) (by exact @boundg20) (by decide) (by decide)

noncomputable def a5roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g16) :=
  PortOrder.labelled g16 (PortOrder.four 2 0 13 0) (PortOrder.four 2 0 14 0) (PortOrder.four 15 0 14 0)
    (PortOrder.forests g2 g1 g19 g1) (PortOrder.four_bounds g2 g1 g19 g1 (by exact @boundg2) (by exact @boundg1) (by exact @boundg19) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g16.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g1 g19 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg16at32 : Universal (edge g16) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g16))).get ([a4, a5] : List (PortOrder.Rule (edge g16))).get 32 16 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g16) 32 :=
  LeafCertificates.relabel g16 g16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg16at32) (by decide)

def g21 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g22 : Edges 13 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g23 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g24 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg24 : Universal (edge g24) 8 :=
  LeafCertificates.relabel g24 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg23 : Universal (edge g23) 10 :=
  combine_pieces g23 g24 g13 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg24) (by exact @boundg13) (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 14 :=
  combine_pieces g22 g6 g23 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg6) (by exact @boundg23) (by decide) (by decide)

noncomputable def a6roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g21) :=
  PortOrder.labelled g21 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests g1 g13 g22 g1) (PortOrder.four_bounds g1 g13 g22 g1 (by exact @boundg1) (by exact @boundg13) (by exact @boundg22) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g21.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g13 g22 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g25 : Edges 14 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g26 : Edges 10 := [(1,0), (1,2), (1,3), (4,5), (4,6), (7,4), (8,7), (9,7)]

theorem boundg26 : Universal (edge g26) 12 :=
  combine_pieces g26 g6 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg6) (by exact @boundg24) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 16 :=
  combine_pieces g25 g4 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg4) (by exact @boundg26) (by decide) (by decide)

noncomputable def a7roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g21) :=
  PortOrder.labelled g21 (PortOrder.four 2 0 14 0) (PortOrder.four 2 0 16 0) (PortOrder.four 16 0 16 0)
    (PortOrder.forests g2 g1 g25 g1) (PortOrder.four_bounds g2 g1 g25 g1 (by exact @boundg2) (by exact @boundg1) (by exact @boundg25) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g21.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g1 g25 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg21at34 : Universal (edge g21) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g21))).get ([a6, a7] : List (PortOrder.Rule (edge g21))).get 34 17 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g21) 34 :=
  LeafCertificates.relabel g21 g21 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg21at34) (by decide)

def g27 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (13,12), (13,14), (13,15)]

def g28 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (6,4), (8,7), (8,9), (8,10)]

theorem boundg28 : Universal (edge g28) 12 :=
  LeafCertificates.relabel g28 SingleBranchCases.ce53dbd5099375142 ([2, 1, 3, 4, 9, 0, 10, 6, 5, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.c5441ab5031a13c12) (by decide)

noncomputable def a8roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g27) :=
  PortOrder.labelled g27 (PortOrder.four 0 3 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g1 g13 g28 g1) (PortOrder.four_bounds g1 g13 g28 g1 (by exact @boundg1) (by exact @boundg13) (by exact @boundg28) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g27.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g13 g28 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g29 : Edges 12 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (9,10), (9,11)]

theorem boundg29 : Universal (edge g29) 14 :=
  LeafCertificates.relabel g29 SingleBranchCases.c499c02101933df31 ([0, 9, 10, 11, 2, 1, 3, 4, 6, 5, 7, 8]).get true (by decide) (by decide) (by exact @SingleBranchCases.cb2126c31513eb970) (by decide)

noncomputable def a9roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g27) :=
  PortOrder.labelled g27 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g2 g1 g29 g1) (PortOrder.four_bounds g2 g1 g29 g1 (by exact @boundg2) (by exact @boundg1) (by exact @boundg29) (by exact @boundg1))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g27.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g1 g29 g1) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg27at30 : Universal (edge g27) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g27))).get ([a8, a9] : List (PortOrder.Rule (edge g27))).get 30 15 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g27) 30 :=
  LeafCertificates.relabel g27 g27 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg27at30) (by decide)

def g30 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g31 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,8), (9,7), (9,10), (9,11)]

def g32 : Edges 8 := [(1,0), (2,0), (3,4), (5,3), (5,6), (5,7)]

theorem boundg32 : Universal (edge g32) 9 :=
  LeafCertificates.relabel g32 PureSites.g1557 ([6, 5, 7, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1557) (by decide)

theorem boundg31 : Universal (edge g31) 13 :=
  combine_pieces g31 g6 g32 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg6) (by exact @boundg32) (by decide) (by decide)

noncomputable def a10roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g30) :=
  PortOrder.labelled g30 (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g1 g13 g31 g1) (PortOrder.four_bounds g1 g13 g31 g1 (by exact @boundg1) (by exact @boundg13) (by exact @boundg31) (by exact @boundg1))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g30.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g13 g31 g1) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g33 : Edges 13 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (10,8), (10,11), (10,12)]

def g34 : Edges 9 := [(1,0), (1,2), (1,3), (4,5), (6,4), (6,7), (6,8)]

theorem boundg34 : Universal (edge g34) 11 :=
  LeafCertificates.relabel g34 NearLeaf.g131 ([4, 5, 6, 7, 0, 8, 1, 2, 3]).get false (by decide) (by decide) (by exact @NearLeaf.boundg131) (by decide)

theorem boundg33 : Universal (edge g33) 15 :=
  combine_pieces g33 g4 g34 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg4) (by exact @boundg34) (by decide) (by decide)

noncomputable def a11roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g30) :=
  PortOrder.labelled g30 (PortOrder.four 2 0 13 0) (PortOrder.four 2 0 15 0) (PortOrder.four 15 0 15 0)
    (PortOrder.forests g2 g1 g33 g1) (PortOrder.four_bounds g2 g1 g33 g1 (by exact @boundg2) (by exact @boundg1) (by exact @boundg33) (by exact @boundg1))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g30.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g1 g33 g1) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg30at32 : Universal (edge g30) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g30))).get ([a10, a11] : List (PortOrder.Rule (edge g30))).get 32 16 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g30) 32 :=
  LeafCertificates.relabel g30 g30 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg30at32) (by decide)

def g35 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g36 : Edges 13 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g37 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (6,7), (6,8)]

theorem boundg37 : Universal (edge g37) 10 :=
  combine_pieces g37 g7 g13 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg7) (by exact @boundg13) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 14 :=
  combine_pieces g36 g6 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg6) (by exact @boundg37) (by decide) (by decide)

noncomputable def a12roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g35) :=
  PortOrder.labelled g35 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests g1 g13 g36 g1) (PortOrder.four_bounds g1 g13 g36 g1 (by exact @boundg1) (by exact @boundg13) (by exact @boundg36) (by exact @boundg1))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g35.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g13 g36 g1) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a13roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g35) :=
  PortOrder.labelled g35 (PortOrder.four 2 0 14 0) (PortOrder.four 2 0 16 0) (PortOrder.four 16 0 16 0)
    (PortOrder.forests g2 g1 g3 g1) (PortOrder.four_bounds g2 g1 g3 g1 (by exact @boundg2) (by exact @boundg1) (by exact @boundg3) (by exact @boundg1))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g35.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g1 g3 g1) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg35at34 : Universal (edge g35) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g35))).get ([a12, a13] : List (PortOrder.Rule (edge g35))).get 34 17 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g35) 34 :=
  LeafCertificates.relabel g35 g35 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg35at34) (by decide)

def g38 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (13,12), (14,13), (15,13)]

def g39 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,9), (11,9)]

def g40 : Edges 8 := [(1,0), (1,2), (1,3), (5,4), (6,5), (7,5)]

theorem boundg40 : Universal (edge g40) 9 :=
  LeafCertificates.relabel g40 PilotChildren.g66 ([3, 2, 4, 5, 1, 0, 6, 7]).get false (by decide) (by decide) (by exact @PilotChildren.boundg66) (by decide)

theorem boundg39 : Universal (edge g39) 13 :=
  combine_pieces g39 g6 g40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg6) (by exact @boundg40) (by decide) (by decide)

noncomputable def a14roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a14 : PortOrder.Rule (edge g38) :=
  PortOrder.labelled g38 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g2 g39 g1) (PortOrder.four_bounds g1 g2 g39 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg39) (by exact @boundg1))
    a14roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g38.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g39 g1) p)) (a14roles e.1) (a14roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg38at30 : Universal (edge g38) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g38))).get ([a14] : List (PortOrder.Rule (edge g38))).get 30 15 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g38) 30 :=
  LeafCertificates.relabel g38 g38 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg38at30) (by decide)

def g41 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g42 : Edges 13 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (10,8), (11,10), (12,10)]

theorem boundg42 : Universal (edge g42) 14 :=
  combine_pieces g42 g6 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg6) (by exact @boundg20) (by decide) (by decide)

noncomputable def a15roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a15 : PortOrder.Rule (edge g41) :=
  PortOrder.labelled g41 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g2 g42 g1) (PortOrder.four_bounds g1 g2 g42 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg42) (by exact @boundg1))
    a15roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g41.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g42 g1) p)) (a15roles e.1) (a15roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg41at32 : Universal (edge g41) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g41))).get ([a15] : List (PortOrder.Rule (edge g41))).get 32 16 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g41) 32 :=
  LeafCertificates.relabel g41 g41 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg41at32) (by decide)

def g43 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g44 : Edges 14 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (8,10), (11,8), (12,11), (13,11)]

theorem boundg44 : Universal (edge g44) 16 :=
  combine_pieces g44 g6 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg6) (by exact @boundg26) (by decide) (by decide)

noncomputable def a16roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a16 : PortOrder.Rule (edge g43) :=
  PortOrder.labelled g43 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g2 g44 g1) (PortOrder.four_bounds g1 g2 g44 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg44) (by exact @boundg1))
    a16roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g43.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g44 g1) p)) (a16roles e.1) (a16roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg43at34 : Universal (edge g43) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g43))).get ([a16] : List (PortOrder.Rule (edge g43))).get 34 17 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g43) 34 :=
  LeafCertificates.relabel g43 g43 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg43at34) (by decide)

def g45 : Edges 19 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g46 : Edges 15 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (8,10), (8,11), (12,8), (13,12), (14,12)]

def g47 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

def g48 : Edges 8 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7)]

theorem boundg47 : Universal (edge g47) 10 :=
  LeafCertificates.relabel g47 PortBatch.g843 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg48 : Universal (edge g48) 10 :=
  LeafCertificates.relabel g48 NearLeaf.g11 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @NearLeaf.boundg11) (by decide)

theorem boundg46 : Universal (edge g46) 17 :=
  combine_pieces g46 g47 g48 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg47) (by exact @boundg48) (by decide) (by decide)

noncomputable def a17roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a17 : PortOrder.Rule (edge g45) :=
  PortOrder.labelled g45 (PortOrder.four 0 2 15 0) (PortOrder.four 0 2 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g1 g2 g46 g1) (PortOrder.four_bounds g1 g2 g46 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg46) (by exact @boundg1))
    a17roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g45.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g46 g1) p)) (a17roles e.1) (a17roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg45at36 : Universal (edge g45) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g45))).get ([a17] : List (PortOrder.Rule (edge g45))).get 36 18 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g45) 36 :=
  LeafCertificates.relabel g45 g45 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg45at36) (by decide)

def g49 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (13,12), (13,14), (13,15)]

def g50 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (9,10), (9,11)]

theorem boundg50 : Universal (edge g50) 14 :=
  LeafCertificates.relabel g50 SingleBranchCases.c787ff2052f75526e ([0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]).get true (by decide) (by decide) (by exact @SingleBranchCases.c6443de7b5fd55bac) (by decide)

noncomputable def a18roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a18 : PortOrder.Rule (edge g49) :=
  PortOrder.labelled g49 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g2 g50 g1) (PortOrder.four_bounds g1 g2 g50 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg50) (by exact @boundg1))
    a18roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g49.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g50 g1) p)) (a18roles e.1) (a18roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg49at30 : Universal (edge g49) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g49))).get ([a18] : List (PortOrder.Rule (edge g49))).get 30 15 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g49) 30 :=
  LeafCertificates.relabel g49 g49 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg49at30) (by decide)

def g51 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g52 : Edges 13 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (10,8), (10,11), (10,12)]

theorem boundg52 : Universal (edge g52) 15 :=
  combine_pieces g52 g6 g34 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg6) (by exact @boundg34) (by decide) (by decide)

noncomputable def a19roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a19 : PortOrder.Rule (edge g51) :=
  PortOrder.labelled g51 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g2 g52 g1) (PortOrder.four_bounds g1 g2 g52 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg52) (by exact @boundg1))
    a19roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g51.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g52 g1) p)) (a19roles e.1) (a19roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg51at32 : Universal (edge g51) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g51))).get ([a19] : List (PortOrder.Rule (edge g51))).get 32 16 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g51) 32 :=
  LeafCertificates.relabel g51 g51 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg51at32) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow24
