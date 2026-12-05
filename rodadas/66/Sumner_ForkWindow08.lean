import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren07
import Sumner_PilotChildren12
import Sumner_PilotChildren23
import Sumner_PortCases02
import Sumner_PortCases04
import Sumner_PortCases06
import Sumner_PortCases07
import Sumner_PortCases09
import Sumner_PortCases15
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer05x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow08
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (13,12), (14,13), (15,13)]

def g1 : Edges 0 := []

def g2 : Edges 2 := []

def g3 : Edges 12 := [(2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (9,8), (10,9), (11,9)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 2 :=
  LeafCertificates.relabel g2 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg3 : Universal (edge g3) 13 :=
  LeafCertificates.relabel g3 SingleBranchCases.c56badc2c619df6ed ([0, 4, 5, 6, 7, 8, 9, 10, 11, 1, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.cecb7285ce531ad4d) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0)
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

def g4 : Edges 17 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g5 : Edges 13 := [(2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,9), (10,8), (11,10), (12,10)]

def g6 : Edges 4 := [(1,0), (1,2), (1,3)]

def g7 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (7,6), (8,6)]

theorem boundg6 : Universal (edge g6) 6 :=
  LeafCertificates.relabel g6 DeferredCases.g6 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg7 : Universal (edge g7) 10 :=
  LeafCertificates.relabel g7 PilotChildren.g462 ([3, 4, 5, 6, 0, 7, 1, 2, 8]).get true (by decide) (by decide) (by exact @PilotChildren.boundg462) (by decide)

theorem boundg5 : Universal (edge g5) 14 :=
  combine_pieces g5 g6 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

noncomputable def a1roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g4) :=
  PortOrder.labelled g4 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g2 g5 g1) (PortOrder.four_bounds g1 g2 g5 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg5) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g5 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg4at32 : Universal (edge g4) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g4))).get ([a1] : List (PortOrder.Rule (edge g4))).get 32 16 (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g4) 32 :=
  LeafCertificates.relabel g4 g4 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg4at32) (by decide)

def g8 : Edges 18 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g9 : Edges 14 := [(2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g10 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g11 : Edges 4 := [(1,0), (2,0), (3,0)]

def g12 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg11 : Universal (edge g11) 6 :=
  LeafCertificates.relabel g11 g6 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg6) (by decide)

theorem boundg12 : Universal (edge g12) 8 :=
  LeafCertificates.relabel g12 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg10 : Universal (edge g10) 12 :=
  combine_pieces g10 g11 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg11) (by exact @boundg12) (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 16 :=
  combine_pieces g9 g6 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg6) (by exact @boundg10) (by decide) (by decide)

noncomputable def a2roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g8) :=
  PortOrder.labelled g8 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g2 g9 g1) (PortOrder.four_bounds g1 g2 g9 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg9) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g9 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg8at34 : Universal (edge g8) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g8))).get ([a2] : List (PortOrder.Rule (edge g8))).get 34 17 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g8) 34 :=
  LeafCertificates.relabel g8 g8 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg8at34) (by decide)

def g13 : Edges 16 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (13,12), (13,14), (13,15)]

theorem case3 : Universal (edge g13) 30 :=
  LeafCertificates.relabel g13 SingleBranchCases.c8f2283c0d172506b ([1, 0, 9, 10, 11, 12, 13, 14, 15, 2, 3, 4, 5, 6, 7, 8]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.c9a0144324ed8b325) (by decide)

def g14 : Edges 17 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g15 : Edges 13 := [(2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,9), (10,8), (10,11), (10,12)]

def g16 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (6,7), (6,8)]

theorem boundg16 : Universal (edge g16) 11 :=
  LeafCertificates.relabel g16 PureSites.g1363 ([6, 5, 7, 8, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1363) (by decide)

theorem boundg15 : Universal (edge g15) 15 :=
  combine_pieces g15 g6 g16 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg6) (by exact @boundg16) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g14) :=
  PortOrder.labelled g14 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g2 g15 g1) (PortOrder.four_bounds g1 g2 g15 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg15) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g14.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g15 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg14at32 : Universal (edge g14) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g14))).get ([a3] : List (PortOrder.Rule (edge g14))).get 32 16 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g14) 32 :=
  LeafCertificates.relabel g14 g14 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg14at32) (by decide)

def g17 : Edges 18 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g18 : Edges 14 := [(2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g19 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (7,8), (7,9)]

def g20 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg20 : Universal (edge g20) 8 :=
  LeafCertificates.relabel g20 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg19 : Universal (edge g19) 12 :=
  combine_pieces g19 g11 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg11) (by exact @boundg20) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 16 :=
  combine_pieces g18 g6 g19 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg6) (by exact @boundg19) (by decide) (by decide)

noncomputable def a4roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g17) :=
  PortOrder.labelled g17 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g2 g18 g1) (PortOrder.four_bounds g1 g2 g18 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg18) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g17.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g18 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg17at34 : Universal (edge g17) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g17))).get ([a4] : List (PortOrder.Rule (edge g17))).get 34 17 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g17) 34 :=
  LeafCertificates.relabel g17 g17 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg17at34) (by decide)

def g21 : Edges 16 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (13,12), (14,13), (15,13)]

def targetg21at30grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g22 : Edges 1 := []

theorem boundg22 : Universal (edge g22) 1 :=
  LeafCertificates.relabel g22 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

theorem targetg21at30mid : PortOrder.Middle (edge g21) 30 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g21) targetg21at30grade 30 14 17 {7}
    [(6,7,true,0), (8,7,true,0), (0,6,false,0), (11,6,false,0), (1,0,true,0), (2,1,false,0), (12,1,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (13,12,false,0), (14,13,false,0), (15,13,false,0), (9,7,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g21) (edge g22) targetg21at30grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg22) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g23 : Edges 15 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,5), (12,11), (13,12), (14,12)]

def g24 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1)]

def g25 : Edges 8 := [(1,0), (2,0), (3,0), (5,4), (6,5), (7,5)]

theorem boundg24 : Universal (edge g24) 12 :=
  LeafCertificates.relabel g24 PortBatch.g540 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg540) (by decide)

theorem boundg25 : Universal (edge g25) 9 :=
  LeafCertificates.relabel g25 PortBatch.g374 ([1, 2, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg374) (by decide)

theorem boundg23 : Universal (edge g23) 16 :=
  combine_pieces g23 g24 g25 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7]).get
    12 9 (by exact @boundg24) (by exact @boundg25) (by decide) (by decide)

def g21p1 : Rule (edge g21) :=
  labelled_rule g21 g23 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg23) (by exact @boundg1) (by decide) (by decide)

def g26 : Edges 15 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,5), (11,0), (12,11), (13,12), (14,12)]

def g27 : Edges 6 := [(1,0), (1,2), (1,3), (1,4), (5,0)]

def g28 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,6), (8,6)]

theorem boundg27 : Universal (edge g27) 10 :=
  LeafCertificates.relabel g27 NearLeaf.g21 ([1, 2, 3, 4, 5, 0]).get false (by decide) (by decide) (by exact @NearLeaf.boundg21) (by decide)

theorem boundg28 : Universal (edge g28) 12 :=
  LeafCertificates.relabel g28 SingleBranchCases.c95db5e0185c2200b ([1, 2, 3, 4, 5, 0, 6, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.cb26d92e7ed5b4bef) (by decide)

theorem boundg26 : Universal (edge g26) 18 :=
  combine_pieces g26 g27 g28 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 5, .inr 6, .inr 7, .inr 8]).get
    10 12 (by exact @boundg27) (by exact @boundg28) (by decide) (by decide)

def g21p0 : Rule (edge g21) :=
  labelled_rule g21 g1 g26 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg1) (by exact @boundg26) (by decide) (by decide)

theorem targetg21at30 : Universal (edge g21) 30 :=
  ScoreSeed.by_scores ([g21p1, g21p0] : List (Rule (edge g21))).get 30 14 17 (by decide) targetg21at30mid

theorem case6 : Universal (edge g21) 30 :=
  LeafCertificates.relabel g21 g21 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg21at30) (by decide)

def g29 : Edges 17 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (12,13), (14,12), (15,14), (16,14)]

def targetg29at32grade : Fin 17 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg29at32mid : PortOrder.Middle (edge g29) 32 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g29) targetg29at32grade 32 15 19 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,false,0), (12,1,false,0), (6,0,true,0), (14,12,false,0), (7,6,false,0), (11,6,false,0), (15,14,false,0), (16,14,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g29) (edge g22) targetg29at32grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @boundg22) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g30 : Edges 16 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,5), (11,12), (13,11), (14,13), (15,13)]

theorem boundg30 : Universal (edge g30) 17 :=
  combine_pieces g30 g24 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 10 (by exact @boundg24) (by exact @boundg7) (by decide) (by decide)

def g29p1 : Rule (edge g29) :=
  labelled_rule g29 g30 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg30) (by exact @boundg1) (by decide) (by decide)

def g31 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,5), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g32 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g33 : Edges 3 := []

def g34 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

theorem boundg33 : Universal (edge g33) 3 :=
  LeafCertificates.relabel g33 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

theorem boundg34 : Universal (edge g34) 8 :=
  LeafCertificates.relabel g34 g12 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg12) (by decide)

def g32p1 : Rule (edge g32) :=
  labelled_rule g32 g33 g34 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @boundg33) (by exact @boundg34) (by decide) (by decide)

def g35 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g36 : Edges 3 := [(1,0), (2,0)]

def g37 : Edges 5 := [(1,0), (2,1), (3,1)]

theorem boundg36 : Universal (edge g36) 4 :=
  LeafCertificates.relabel g36 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg37 : Universal (edge g37) 5 :=
  LeafCertificates.relabel g37 PortBatch.g350 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

def g35p4 : Rule (edge g35) :=
  labelled_rule g35 g36 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg36) (by exact @boundg37) (by decide) (by decide)

def g35p1 : Rule (edge g35) :=
  labelled_rule g35 g2 g34 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 8 (by exact @boundg2) (by exact @boundg34) (by decide) (by decide)

def g38 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (5,3), (6,5), (7,5)]

def g39 : Edges 5 := [(1,0), (2,1), (3,0), (3,4)]

theorem boundg39 : Universal (edge g39) 5 :=
  LeafCertificates.relabel g39 PilotChildren.g277 ([0, 2, 3, 1, 4]).get true (by decide) (by decide) (by exact @PilotChildren.boundg277) (by decide)

def g38p5 : Rule (edge g38) :=
  labelled_rule g38 g2 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg2) (by exact @boundg39) (by decide) (by decide)

def g40 : Edges 7 := [(1,0), (2,0), (2,3), (4,2), (5,4), (6,4)]

theorem boundg40 : Universal (edge g40) 8 :=
  LeafCertificates.relabel g40 SingleBranchCases.c927cb0b667b04fdf ([2, 3, 0, 1, 4, 5, 6]).get false (by decide) (by decide) (by exact @SingleBranchCases.cdff3f0aed8129e77) (by decide)

def g38p2 : Rule (edge g38) :=
  labelled_rule g38 g1 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg40) (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 10 :=
  by_window ([g38p5, g38p2] : List (Rule (edge g38))).get 10 0 5 (by decide) (by decide)

def g35p2 : Rule (edge g35) :=
  labelled_rule g35 g1 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg38) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 12 :=
  by_window ([g35p4, g35p1, g35p2] : List (Rule (edge g35))).get 12 0 5 (by decide) (by decide)

def g32p2 : Rule (edge g32) :=
  labelled_rule g32 g1 g35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg1) (by exact @boundg35) (by decide) (by decide)

def g41 : Edges 6 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg41 : Universal (edge g41) 7 :=
  LeafCertificates.relabel g41 DeferredCases.g37 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @DeferredCases.boundg37) (by decide)

def g32p5 : Rule (edge g32) :=
  labelled_rule g32 g36 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg36) (by exact @boundg41) (by decide) (by decide)

def g42 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6)]

theorem boundg42 : Universal (edge g42) 10 :=
  LeafCertificates.relabel g42 PendantCases.g35 ([1, 2, 3, 4, 5, 0, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg35) (by decide)

def g32p7 : Rule (edge g32) :=
  labelled_rule g32 g2 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg2) (by exact @boundg42) (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 14 :=
  by_window ([g32p1, g32p2, g32p5, g32p7] : List (Rule (edge g32))).get 14 0 7 (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 20 :=
  combine_pieces g31 g32 g27 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 10 (by exact @boundg32) (by exact @boundg27) (by decide) (by decide)

def g29p0 : Rule (edge g29) :=
  labelled_rule g29 g1 g31 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg1) (by exact @boundg31) (by decide) (by decide)

theorem targetg29at32 : Universal (edge g29) 32 :=
  ScoreSeed.by_scores ([g29p1, g29p0] : List (Rule (edge g29))).get 32 15 19 (by decide) targetg29at32mid

theorem case7 : Universal (edge g29) 32 :=
  LeafCertificates.relabel g29 g29 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg29at32) (by decide)

def g43 : Edges 18 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g44 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,5), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g45 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g46 : Edges 7 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg46 : Universal (edge g46) 7 :=
  LeafCertificates.relabel g46 DeferredCases.g41 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @DeferredCases.boundg41) (by decide)

def g45p5 : Rule (edge g45) :=
  labelled_rule g45 g36 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg36) (by exact @boundg46) (by decide) (by decide)

def g47 : Edges 10 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g48 : Edges 6 := [(1,0), (2,1), (3,1)]

theorem boundg48 : Universal (edge g48) 6 :=
  LeafCertificates.relabel g48 PortBatch.g389 ([1, 0, 4, 5, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg389) (by decide)

def g47p4 : Rule (edge g47) :=
  labelled_rule g47 g36 g48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg36) (by exact @boundg48) (by decide) (by decide)

def g49 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg49 : Universal (edge g49) 10 :=
  LeafCertificates.relabel g49 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

def g47p1 : Rule (edge g47) :=
  labelled_rule g47 g2 g49 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 10 (by exact @boundg2) (by exact @boundg49) (by decide) (by decide)

def g50 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (8,7)]

def g51 : Edges 2 := [(1,0)]

theorem boundg51 : Universal (edge g51) 2 :=
  LeafCertificates.relabel g51 DeferredCases.g3 ([1, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

def g50p4 : Rule (edge g50) :=
  labelled_rule g50 g51 g48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg51) (by exact @boundg48) (by decide) (by decide)

def g52 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3), (7,6)]

def g53 : Edges 5 := [(1,0), (2,1)]

theorem boundg53 : Universal (edge g53) 5 :=
  LeafCertificates.relabel g53 PortBatch.g393 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg393) (by decide)

def g52p3 : Rule (edge g52) :=
  labelled_rule g52 g51 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg51) (by exact @boundg53) (by decide) (by decide)

def g54 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (5,4)]

theorem boundg54 : Universal (edge g54) 8 :=
  LeafCertificates.relabel g54 PortBatch.g119 ([2, 1, 3, 4, 0, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

def g52p1 : Rule (edge g52) :=
  labelled_rule g52 g22 g54 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 8 (by exact @boundg22) (by exact @boundg54) (by decide) (by decide)

def g55 : Edges 7 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3)]

theorem boundg55 : Universal (edge g55) 9 :=
  LeafCertificates.relabel g55 PortBatch.g392 ([1, 0, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg392) (by decide)

def g52p7 : Rule (edge g52) :=
  labelled_rule g52 g1 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ())]).get
    0 9 (by exact @boundg1) (by exact @boundg55) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 10 :=
  by_window ([g52p3, g52p1, g52p7] : List (Rule (edge g52))).get 10 0 5 (by decide) (by decide)

def g50p2 : Rule (edge g50) :=
  labelled_rule g50 g1 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg52) (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 12 :=
  by_window ([g50p4, g50p2] : List (Rule (edge g50))).get 12 0 6 (by decide) (by decide)

def g47p8 : Rule (edge g47) :=
  labelled_rule g47 g1 g50 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 12 (by exact @boundg1) (by exact @boundg50) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 14 :=
  by_window ([g47p4, g47p1, g47p8] : List (Rule (edge g47))).get 14 0 6 (by decide) (by decide)

def g45p2 : Rule (edge g45) :=
  labelled_rule g45 g1 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg1) (by exact @boundg47) (by decide) (by decide)

def g56 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

theorem boundg56 : Universal (edge g56) 12 :=
  LeafCertificates.relabel g56 SingleBranchCases.cd6549060a0192647 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @SingleBranchCases.ca31f54ecd36a256c) (by decide)

def g45p8 : Rule (edge g45) :=
  labelled_rule g45 g2 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 12 (by exact @boundg2) (by exact @boundg56) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 16 :=
  by_window ([g45p5, g45p2, g45p8] : List (Rule (edge g45))).get 16 0 7 (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 21 :=
  combine_pieces g44 g45 g27 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 10 (by exact @boundg45) (by exact @boundg27) (by decide) (by decide)

def g43p0 : Rule (edge g43) :=
  labelled_rule g43 g1 g44 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @boundg1) (by exact @boundg44) (by decide) (by decide)

def g57 : Edges 11 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,5)]

theorem boundg57 : Universal (edge g57) 13 :=
  LeafCertificates.relabel g57 PureSites.g1278 ([0, 8, 7, 9, 10, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1278) (by decide)

noncomputable def a5roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g43) :=
  PortOrder.labelled g43 (PortOrder.four 3 2 11 0) (PortOrder.four 4 2 13 0) (PortOrder.four 4 16 16 0)
    (PortOrder.forests g36 g2 g57 g1) (PortOrder.four_bounds g36 g2 g57 g1 (by exact @boundg36) (by exact @boundg2) (by exact @boundg57) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g43.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g36 g2 g57 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg43at34 : Universal (edge g43) 34 :=
  PortOrder.by_crossing ([g43p0] : List (Rule (edge g43))).get ([a5] : List (PortOrder.Rule (edge g43))).get 34 17 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g43) 34 :=
  LeafCertificates.relabel g43 g43 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg43at34) (by decide)

def g58 : Edges 16 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (13,12), (13,14), (13,15)]

def targetg58at30grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg58at30mid : PortOrder.Middle (edge g58) 30 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g58) targetg58at30grade 30 14 18 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (0,6,false,0), (11,6,false,0), (1,0,true,0), (2,1,false,0), (12,1,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (13,12,false,0), (14,13,true,0), (15,13,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g58) (edge g22) targetg58at30grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @boundg22) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g59 : Edges 15 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (11,1), (12,11), (12,13), (12,14)]

def g60 : Edges 10 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (7,8), (7,9)]

def g61 : Edges 5 := [(0,1), (0,2), (0,3)]

def g62 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1)]

theorem boundg62 : Universal (edge g62) 10 :=
  LeafCertificates.relabel g62 SingleBranchCases.c66d2fc24682edb5f ([1, 0, 3, 4, 5, 6, 2, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.c75c59e19ac6e26d9) (by decide)

def g60p7 : Rule (edge g60) :=
  labelled_rule g60 g1 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg1) (by exact @boundg62) (by decide) (by decide)

def g63 : Edges 6 := [(0,1), (2,1), (3,2), (3,4), (3,5)]

theorem boundg63 : Universal (edge g63) 8 :=
  LeafCertificates.relabel g63 PilotChildren.g862 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

def g60p2 : Rule (edge g60) :=
  labelled_rule g60 g33 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @boundg33) (by exact @boundg63) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 16 :=
  by_window ([g60p7, g60p2] : List (Rule (edge g60))).get 16 0 8 (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 6 :=
  LeafCertificates.relabel g61 DeferredCases.g5 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @DeferredCases.boundg5) (by decide)

theorem boundg59 : Universal (edge g59) 16 :=
  combine_pieces g59 g60 g61 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @boundg60) (by exact @boundg61) (by decide) (by decide)

def g58p6 : Rule (edge g58) :=
  labelled_rule g58 g59 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg59) (by exact @boundg1) (by decide) (by decide)

def g64 : Edges 15 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,5), (11,0), (12,11), (12,13), (12,14)]

def g65 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (6,7), (6,8)]

theorem boundg65 : Universal (edge g65) 14 :=
  LeafCertificates.relabel g65 SingleBranchCases.c9f92b8c721cb06d1 ([1, 2, 3, 4, 5, 0, 6, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.c68135df548ab6eb0) (by decide)

theorem boundg64 : Universal (edge g64) 19 :=
  combine_pieces g64 g65 g27 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 10 (by exact @boundg65) (by exact @boundg27) (by decide) (by decide)

def g58p0 : Rule (edge g58) :=
  labelled_rule g58 g1 g64 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @boundg1) (by exact @boundg64) (by decide) (by decide)

theorem targetg58at30 : Universal (edge g58) 30 :=
  ScoreSeed.by_scores ([g58p6, g58p0] : List (Rule (edge g58))).get 30 14 18 (by decide) targetg58at30mid

theorem case9 : Universal (edge g58) 30 :=
  LeafCertificates.relabel g58 g58 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg58at30) (by decide)

def g66 : Edges 17 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (12,13), (14,12), (14,15), (14,16)]

def targetg66at32grade : Fin 17 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg66at32mid : PortOrder.Middle (edge g66) 32 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g66) targetg66at32grade 32 15 19 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,false,0), (12,1,false,0), (6,0,true,0), (14,12,false,0), (7,6,false,0), (11,6,false,0), (15,14,true,0), (16,14,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g66) (edge g22) targetg66at32grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @boundg22) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g67 : Edges 16 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g68 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (8,6), (8,9), (8,10)]

def g69 : Edges 10 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7)]

def g70 : Edges 8 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7)]

theorem boundg70 : Universal (edge g70) 11 :=
  LeafCertificates.relabel g70 SingleBranchCases.c0b05aa3b96df34d5 ([0, 2, 3, 4, 5, 6, 1, 7]).get false (by decide) (by decide) (by exact @SingleBranchCases.c0c26879a84d394bb) (by decide)

theorem boundg69 : Universal (edge g69) 11 :=
  combine_pieces g69 g70 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg70) (by exact @boundg2) (by decide) (by decide)

def g68p8 : Rule (edge g68) :=
  labelled_rule g68 g1 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg1) (by exact @boundg69) (by decide) (by decide)

def g71 : Edges 3 := [(0,1), (0,2)]

def g72 : Edges 7 := [(0,1), (2,1), (3,2), (4,2), (5,2)]

theorem boundg71 : Universal (edge g71) 4 :=
  LeafCertificates.relabel g71 g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg36) (by decide)

theorem boundg72 : Universal (edge g72) 8 :=
  LeafCertificates.relabel g72 SingleBranchCases.c3165e793cc359389 ([1, 0, 3, 4, 5, 6, 2]).get true (by decide) (by decide) (by exact @SingleBranchCases.c60b695e6a2a53ae8) (by decide)

def g68p6 : Rule (edge g68) :=
  labelled_rule g68 g71 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg71) (by exact @boundg72) (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 16 :=
  by_window ([g68p8, g68p6] : List (Rule (edge g68))).get 16 0 8 (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 17 :=
  combine_pieces g67 g68 g61 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @boundg68) (by exact @boundg61) (by decide) (by decide)

def g66p6 : Rule (edge g66) :=
  labelled_rule g66 g67 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg67) (by exact @boundg1) (by decide) (by decide)

def g73 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,5), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g74 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g75 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6)]

theorem boundg75 : Universal (edge g75) 10 :=
  LeafCertificates.relabel g75 SingleBranchCases.c81d5432ff34a94c6 ([2, 3, 4, 5, 6, 1, 0, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.ca4980fadb163d9d1) (by decide)

def g74p7 : Rule (edge g74) :=
  labelled_rule g74 g1 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg1) (by exact @boundg75) (by decide) (by decide)

def g74p5 : Rule (edge g74) :=
  labelled_rule g74 g71 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg71) (by exact @boundg41) (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 14 :=
  by_window ([g74p7, g74p5] : List (Rule (edge g74))).get 14 0 7 (by decide) (by decide)

theorem boundg73 : Universal (edge g73) 20 :=
  combine_pieces g73 g74 g27 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 10 (by exact @boundg74) (by exact @boundg27) (by decide) (by decide)

def g66p0 : Rule (edge g66) :=
  labelled_rule g66 g1 g73 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg1) (by exact @boundg73) (by decide) (by decide)

theorem targetg66at32 : Universal (edge g66) 32 :=
  ScoreSeed.by_scores ([g66p6, g66p0] : List (Rule (edge g66))).get 32 15 19 (by decide) targetg66at32mid

theorem case10 : Universal (edge g66) 32 :=
  LeafCertificates.relabel g66 g66 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg66at32) (by decide)

def g76 : Edges 18 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g77 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,5), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g78 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g78p5 : Rule (edge g78) :=
  labelled_rule g78 g71 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg71) (by exact @boundg46) (by decide) (by decide)

def g79 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

theorem boundg79 : Universal (edge g79) 12 :=
  LeafCertificates.relabel g79 SingleBranchCases.cd50f6dae879f4de5 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @SingleBranchCases.caf3c2f7d500c7960) (by decide)

def g78p8 : Rule (edge g78) :=
  labelled_rule g78 g1 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg1) (by exact @boundg79) (by decide) (by decide)

def g80 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg80 : Universal (edge g80) 10 :=
  LeafCertificates.relabel g80 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

def g78p1 : Rule (edge g78) :=
  labelled_rule g78 g33 g80 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @boundg33) (by exact @boundg80) (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 15 :=
  by_window ([g78p5, g78p8, g78p1] : List (Rule (edge g78))).get 15 0 7 (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 21 :=
  combine_pieces g77 g78 g27 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 10 (by exact @boundg78) (by exact @boundg27) (by decide) (by decide)

def g76p0 : Rule (edge g76) :=
  labelled_rule g76 g1 g77 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @boundg1) (by exact @boundg77) (by decide) (by decide)

noncomputable def a6roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g76) :=
  PortOrder.labelled g76 (PortOrder.four 3 2 11 0) (PortOrder.four 4 2 13 0) (PortOrder.four 4 16 16 0)
    (PortOrder.forests g71 g2 g57 g1) (PortOrder.four_bounds g71 g2 g57 g1 (by exact @boundg71) (by exact @boundg2) (by exact @boundg57) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g76.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g71 g2 g57 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg76at34 : Universal (edge g76) 34 :=
  PortOrder.by_crossing ([g76p0] : List (Rule (edge g76))).get ([a6] : List (PortOrder.Rule (edge g76))).get 34 17 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g76) 34 :=
  LeafCertificates.relabel g76 g76 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg76at34) (by decide)

def g81 : Edges 16 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (13,12), (14,13), (15,13)]

def g82 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (8,7), (9,8), (10,8)]

def g83 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg83 : Universal (edge g83) 5 :=
  LeafCertificates.relabel g83 NearLeaf.g142 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem boundg82 : Universal (edge g82) 12 :=
  combine_pieces g82 g24 g83 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 5 (by exact @boundg24) (by exact @boundg83) (by decide) (by decide)

noncomputable def a7roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g81) :=
  PortOrder.labelled g81 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g33 g82 g1) (PortOrder.four_bounds g1 g33 g82 g1 (by exact @boundg1) (by exact @boundg33) (by exact @boundg82) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g81.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g33 g82 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg81at30 : Universal (edge g81) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g81))).get ([a7] : List (PortOrder.Rule (edge g81))).get 30 15 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g81) 30 :=
  LeafCertificates.relabel g81 g81 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg81at30) (by decide)

def g84 : Edges 17 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g85 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,8), (9,7), (10,9), (11,9)]

def g86 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg86 : Universal (edge g86) 6 :=
  LeafCertificates.relabel g86 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg85 : Universal (edge g85) 13 :=
  combine_pieces g85 g24 g86 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    12 6 (by exact @boundg24) (by exact @boundg86) (by decide) (by decide)

noncomputable def a8roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g84) :=
  PortOrder.labelled g84 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g33 g85 g1) (PortOrder.four_bounds g1 g33 g85 g1 (by exact @boundg1) (by exact @boundg33) (by exact @boundg85) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g84.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g33 g85 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg84at32 : Universal (edge g84) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g84))).get ([a8] : List (PortOrder.Rule (edge g84))).get 32 16 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g84) 32 :=
  LeafCertificates.relabel g84 g84 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg84at32) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow08
