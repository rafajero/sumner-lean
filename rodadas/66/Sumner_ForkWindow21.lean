import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren02
import Sumner_PortCases04
import Sumner_PortCases06
import Sumner_PortCases07
import Sumner_PortCases12
import Sumner_PortCases15
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer06x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow21
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (13,12), (13,14), (13,15)]

def g1 : Edges 0 := []

def g2 : Edges 3 := [(1,0), (2,0)]

def g3 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (5,6), (8,7), (8,9), (8,10)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 4 :=
  LeafCertificates.relabel g2 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg3 : Universal (edge g3) 12 :=
  LeafCertificates.relabel g3 SingleBranchCases.c27f5d0888828a199 ([2, 1, 3, 4, 0, 9, 10, 6, 5, 7, 8]).get true (by decide) (by decide) (by exact @SingleBranchCases.c6bce324a84cd929f) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 3 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g1 g2 g3 g1) (PortOrder.four_bounds g1 g2 g3 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg3) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g3 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g4 : Edges 2 := [(0,1)]

def g5 : Edges 12 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (9,10), (9,11)]

theorem boundg4 : Universal (edge g4) 2 :=
  LeafCertificates.relabel g4 DeferredCases.g3 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

theorem boundg5 : Universal (edge g5) 14 :=
  LeafCertificates.relabel g5 SingleBranchCases.c499c02101933df31 ([0, 9, 10, 11, 2, 1, 3, 4, 6, 5, 7, 8]).get true (by decide) (by decide) (by exact @SingleBranchCases.cb2126c31513eb970) (by decide)

noncomputable def a1roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g4 g1 g5 g1) (PortOrder.four_bounds g4 g1 g5 g1 (by exact @boundg4) (by exact @boundg1) (by exact @boundg5) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g1 g5 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg0at30 : Universal (edge g0) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g0))).get ([a0, a1] : List (PortOrder.Rule (edge g0))).get 30 15 (by decide) (by decide) (by decide)

theorem case0 : Universal (edge g0) 30 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg0at30) (by decide)

def g6 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g7 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (5,6), (7,8), (9,7), (9,10), (9,11)]

def g8 : Edges 4 := [(1,0), (1,2), (1,3)]

def g9 : Edges 8 := [(1,0), (1,2), (3,4), (5,3), (5,6), (5,7)]

theorem boundg8 : Universal (edge g8) 6 :=
  LeafCertificates.relabel g8 DeferredCases.g6 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg9 : Universal (edge g9) 9 :=
  LeafCertificates.relabel g9 PureSites.g1500 ([0, 1, 2, 5, 6, 4, 3, 7]).get true (by decide) (by decide) (by exact @PureSites.boundg1500) (by decide)

theorem boundg7 : Universal (edge g7) 13 :=
  combine_pieces g7 g8 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

noncomputable def a2roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g6) :=
  PortOrder.labelled g6 (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g1 g2 g7 g1) (PortOrder.four_bounds g1 g2 g7 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg7) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g7 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g10 : Edges 13 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (10,8), (10,11), (10,12)]

def g11 : Edges 4 := [(0,1), (2,1), (3,1)]

def g12 : Edges 9 := [(1,0), (1,2), (1,3), (4,5), (6,4), (6,7), (6,8)]

theorem boundg11 : Universal (edge g11) 6 :=
  LeafCertificates.relabel g11 g8 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg8) (by decide)

theorem boundg12 : Universal (edge g12) 11 :=
  LeafCertificates.relabel g12 NearLeaf.g131 ([4, 5, 6, 7, 0, 8, 1, 2, 3]).get false (by decide) (by decide) (by exact @NearLeaf.boundg131) (by decide)

theorem boundg10 : Universal (edge g10) 15 :=
  combine_pieces g10 g11 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg11) (by exact @boundg12) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g6) :=
  PortOrder.labelled g6 (PortOrder.four 2 0 13 0) (PortOrder.four 2 0 15 0) (PortOrder.four 15 0 15 0)
    (PortOrder.forests g4 g1 g10 g1) (PortOrder.four_bounds g4 g1 g10 g1 (by exact @boundg4) (by exact @boundg1) (by exact @boundg10) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g1 g10 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg6at32 : Universal (edge g6) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g6))).get ([a2, a3] : List (PortOrder.Rule (edge g6))).get 32 16 (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g6) 32 :=
  LeafCertificates.relabel g6 g6 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg6at32) (by decide)

def g13 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g14 : Edges 13 := [(1,0), (1,2), (1,3), (5,4), (5,6), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g15 : Edges 9 := [(1,0), (1,2), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g16 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

def g17 : Edges 3 := [(1,0), (1,2)]

theorem boundg16 : Universal (edge g16) 8 :=
  LeafCertificates.relabel g16 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg17 : Universal (edge g17) 4 :=
  LeafCertificates.relabel g17 g2 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg2) (by decide)

theorem boundg15 : Universal (edge g15) 10 :=
  combine_pieces g15 g16 g17 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg16) (by exact @boundg17) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 14 :=
  combine_pieces g14 g8 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg8) (by exact @boundg15) (by decide) (by decide)

noncomputable def a4roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g13) :=
  PortOrder.labelled g13 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests g1 g2 g14 g1) (PortOrder.four_bounds g1 g2 g14 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg14) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g14 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g18 : Edges 14 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g19 : Edges 10 := [(1,0), (1,2), (1,3), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg19 : Universal (edge g19) 12 :=
  combine_pieces g19 g8 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg8) (by exact @boundg16) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 16 :=
  combine_pieces g18 g11 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg11) (by exact @boundg19) (by decide) (by decide)

noncomputable def a5roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g13) :=
  PortOrder.labelled g13 (PortOrder.four 2 0 14 0) (PortOrder.four 2 0 16 0) (PortOrder.four 16 0 16 0)
    (PortOrder.forests g4 g1 g18 g1) (PortOrder.four_bounds g4 g1 g18 g1 (by exact @boundg4) (by exact @boundg1) (by exact @boundg18) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g1 g18 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg13at34 : Universal (edge g13) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g13))).get ([a4, a5] : List (PortOrder.Rule (edge g13))).get 34 17 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g13) 34 :=
  LeafCertificates.relabel g13 g13 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg13at34) (by decide)

def g20 : Edges 19 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g21 : Edges 14 := [(1,0), (1,2), (1,3), (5,4), (5,6), (7,8), (7,9), (7,10), (11,7), (11,12), (11,13)]

def g22 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

def g23 : Edges 7 := [(1,0), (1,2), (1,3), (5,4), (5,6)]

theorem boundg22 : Universal (edge g22) 10 :=
  LeafCertificates.relabel g22 PendantCases.g648 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg23 : Universal (edge g23) 8 :=
  LeafCertificates.relabel g23 PortBatch.g655 ([1, 0, 2, 3, 5, 4, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg21 : Universal (edge g21) 15 :=
  combine_pieces g21 g22 g23 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg22) (by exact @boundg23) (by decide) (by decide)

noncomputable def a6roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g20) :=
  PortOrder.labelled g20 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests g1 g2 g21 g1) (PortOrder.four_bounds g1 g2 g21 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg21) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g20.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g21 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g24 : Edges 15 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (8,10), (8,11), (12,8), (12,13), (12,14)]

def g25 : Edges 8 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7)]

theorem boundg25 : Universal (edge g25) 10 :=
  LeafCertificates.relabel g25 PureSites.g1989 ([4, 5, 6, 7, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg1989) (by decide)

theorem boundg24 : Universal (edge g24) 17 :=
  combine_pieces g24 g22 g25 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg22) (by exact @boundg25) (by decide) (by decide)

noncomputable def a7roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g20) :=
  PortOrder.labelled g20 (PortOrder.four 2 0 15 0) (PortOrder.four 2 0 17 0) (PortOrder.four 17 0 17 0)
    (PortOrder.forests g4 g1 g24 g1) (PortOrder.four_bounds g4 g1 g24 g1 (by exact @boundg4) (by exact @boundg1) (by exact @boundg24) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g20.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g1 g24 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg20at36 : Universal (edge g20) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g20))).get ([a6, a7] : List (PortOrder.Rule (edge g20))).get 36 18 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g20) 36 :=
  LeafCertificates.relabel g20 g20 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg20at36) (by decide)

def g26 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (13,12), (14,13), (15,13)]

def g27 : Edges 2 := [(1,0)]

def g28 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,9), (11,9)]

theorem boundg27 : Universal (edge g27) 2 :=
  LeafCertificates.relabel g27 g4 ([1, 0]).get false (by decide) (by decide) (by exact @boundg4) (by decide)

def g29 : Edges 8 := [(1,0), (1,2), (1,3), (5,4), (6,5), (7,5)]

theorem boundg29 : Universal (edge g29) 9 :=
  LeafCertificates.relabel g29 PilotChildren.g66 ([3, 2, 4, 5, 1, 0, 6, 7]).get false (by decide) (by decide) (by exact @PilotChildren.boundg66) (by decide)

theorem boundg28 : Universal (edge g28) 13 :=
  combine_pieces g28 g8 g29 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg8) (by exact @boundg29) (by decide) (by decide)

noncomputable def a8roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g26) :=
  PortOrder.labelled g26 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g27 g28 g1) (PortOrder.four_bounds g1 g27 g28 g1 (by exact @boundg1) (by exact @boundg27) (by exact @boundg28) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g26.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g27 g28 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg26at30 : Universal (edge g26) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g26))).get ([a8] : List (PortOrder.Rule (edge g26))).get 30 15 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g26) 30 :=
  LeafCertificates.relabel g26 g26 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg26at30) (by decide)

def g30 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g31 : Edges 13 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (10,8), (11,10), (12,10)]

def g32 : Edges 9 := [(1,0), (1,2), (1,3), (4,5), (6,4), (7,6), (8,6)]

theorem boundg32 : Universal (edge g32) 10 :=
  LeafCertificates.relabel g32 PortBatch.g341 ([4, 3, 5, 6, 1, 2, 0, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg341) (by decide)

theorem boundg31 : Universal (edge g31) 14 :=
  combine_pieces g31 g8 g32 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg8) (by exact @boundg32) (by decide) (by decide)

noncomputable def a9roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g30) :=
  PortOrder.labelled g30 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g27 g31 g1) (PortOrder.four_bounds g1 g27 g31 g1 (by exact @boundg1) (by exact @boundg27) (by exact @boundg31) (by exact @boundg1))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g30.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g27 g31 g1) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg30at32 : Universal (edge g30) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g30))).get ([a9] : List (PortOrder.Rule (edge g30))).get 32 16 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g30) 32 :=
  LeafCertificates.relabel g30 g30 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg30at32) (by decide)

def g33 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g34 : Edges 14 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g35 : Edges 10 := [(1,0), (1,2), (1,3), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g36 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg36 : Universal (edge g36) 8 :=
  LeafCertificates.relabel g36 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg35 : Universal (edge g35) 12 :=
  combine_pieces g35 g8 g36 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg8) (by exact @boundg36) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 16 :=
  combine_pieces g34 g8 g35 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg8) (by exact @boundg35) (by decide) (by decide)

noncomputable def a10roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g33) :=
  PortOrder.labelled g33 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g27 g34 g1) (PortOrder.four_bounds g1 g27 g34 g1 (by exact @boundg1) (by exact @boundg27) (by exact @boundg34) (by exact @boundg1))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g33.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g27 g34 g1) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg33at34 : Universal (edge g33) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g33))).get ([a10] : List (PortOrder.Rule (edge g33))).get 34 17 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g33) 34 :=
  LeafCertificates.relabel g33 g33 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg33at34) (by decide)

def g37 : Edges 19 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g38 : Edges 15 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (8,10), (8,11), (12,8), (13,12), (14,12)]

def g39 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

def g40 : Edges 8 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7)]

theorem boundg39 : Universal (edge g39) 10 :=
  LeafCertificates.relabel g39 PortBatch.g843 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg40 : Universal (edge g40) 10 :=
  LeafCertificates.relabel g40 NearLeaf.g11 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @NearLeaf.boundg11) (by decide)

theorem boundg38 : Universal (edge g38) 17 :=
  combine_pieces g38 g39 g40 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg39) (by exact @boundg40) (by decide) (by decide)

noncomputable def a11roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g37) :=
  PortOrder.labelled g37 (PortOrder.four 0 2 15 0) (PortOrder.four 0 2 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g1 g27 g38 g1) (PortOrder.four_bounds g1 g27 g38 g1 (by exact @boundg1) (by exact @boundg27) (by exact @boundg38) (by exact @boundg1))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g37.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g27 g38 g1) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg37at36 : Universal (edge g37) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g37))).get ([a11] : List (PortOrder.Rule (edge g37))).get 36 18 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g37) 36 :=
  LeafCertificates.relabel g37 g37 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg37at36) (by decide)

def g41 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (13,12), (13,14), (13,15)]

def g42 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (9,10), (9,11)]

theorem boundg42 : Universal (edge g42) 14 :=
  LeafCertificates.relabel g42 SingleBranchCases.c787ff2052f75526e ([0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]).get true (by decide) (by decide) (by exact @SingleBranchCases.c6443de7b5fd55bac) (by decide)

noncomputable def a12roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g41) :=
  PortOrder.labelled g41 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g27 g42 g1) (PortOrder.four_bounds g1 g27 g42 g1 (by exact @boundg1) (by exact @boundg27) (by exact @boundg42) (by exact @boundg1))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g41.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g27 g42 g1) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg41at30 : Universal (edge g41) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g41))).get ([a12] : List (PortOrder.Rule (edge g41))).get 30 15 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g41) 30 :=
  LeafCertificates.relabel g41 g41 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg41at30) (by decide)

def g43 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g44 : Edges 13 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (10,8), (10,11), (10,12)]

theorem boundg44 : Universal (edge g44) 15 :=
  combine_pieces g44 g8 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg8) (by exact @boundg12) (by decide) (by decide)

noncomputable def a13roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g43) :=
  PortOrder.labelled g43 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g27 g44 g1) (PortOrder.four_bounds g1 g27 g44 g1 (by exact @boundg1) (by exact @boundg27) (by exact @boundg44) (by exact @boundg1))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g43.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g27 g44 g1) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg43at32 : Universal (edge g43) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g43))).get ([a13] : List (PortOrder.Rule (edge g43))).get 32 16 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g43) 32 :=
  LeafCertificates.relabel g43 g43 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg43at32) (by decide)

def g45 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g46 : Edges 14 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (8,10), (11,8), (11,12), (11,13)]

theorem boundg46 : Universal (edge g46) 16 :=
  combine_pieces g46 g8 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg8) (by exact @boundg19) (by decide) (by decide)

noncomputable def a14roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a14 : PortOrder.Rule (edge g45) :=
  PortOrder.labelled g45 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g27 g46 g1) (PortOrder.four_bounds g1 g27 g46 g1 (by exact @boundg1) (by exact @boundg27) (by exact @boundg46) (by exact @boundg1))
    a14roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g45.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g27 g46 g1) p)) (a14roles e.1) (a14roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg45at34 : Universal (edge g45) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g45))).get ([a14] : List (PortOrder.Rule (edge g45))).get 34 17 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g45) 34 :=
  LeafCertificates.relabel g45 g45 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg45at34) (by decide)

def g47 : Edges 19 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g48 : Edges 15 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (8,10), (8,11), (12,8), (12,13), (12,14)]

theorem boundg48 : Universal (edge g48) 17 :=
  combine_pieces g48 g22 g40 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg22) (by exact @boundg40) (by decide) (by decide)

noncomputable def a15roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a15 : PortOrder.Rule (edge g47) :=
  PortOrder.labelled g47 (PortOrder.four 0 2 15 0) (PortOrder.four 0 2 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g1 g27 g48 g1) (PortOrder.four_bounds g1 g27 g48 g1 (by exact @boundg1) (by exact @boundg27) (by exact @boundg48) (by exact @boundg1))
    a15roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g47.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g27 g48 g1) p)) (a15roles e.1) (a15roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg47at36 : Universal (edge g47) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g47))).get ([a15] : List (PortOrder.Rule (edge g47))).get 36 18 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g47) 36 :=
  LeafCertificates.relabel g47 g47 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg47at36) (by decide)

def g49 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (13,12), (14,13), (15,13)]

def g50 : Edges 15 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (9,10), (12,11), (13,12), (14,12)]

def g51 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (5,6), (8,7), (9,8), (10,8)]

def g52 : Edges 7 := [(1,0), (1,2), (4,3), (5,4), (6,4)]

theorem boundg52 : Universal (edge g52) 8 :=
  LeafCertificates.relabel g52 PortBatch.g391 ([5, 0, 6, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg391) (by decide)

theorem boundg51 : Universal (edge g51) 12 :=
  combine_pieces g51 g8 g52 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg8) (by exact @boundg52) (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 16 :=
  combine_pieces g50 g8 g51 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg8) (by exact @boundg51) (by decide) (by decide)

def g49p0 : Rule (edge g49) :=
  labelled_rule g49 g50 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg50) (by exact @boundg1) (by decide) (by decide)

def g53 : Edges 3 := [(0,1), (0,2)]

theorem boundg53 : Universal (edge g53) 4 :=
  LeafCertificates.relabel g53 g17 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg17) (by decide)

noncomputable def a16roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a16 : PortOrder.Rule (edge g49) :=
  PortOrder.labelled g49 (PortOrder.four 3 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests g53 g1 g51 g1) (PortOrder.four_bounds g53 g1 g51 g1 (by exact @boundg53) (by exact @boundg1) (by exact @boundg51) (by exact @boundg1))
    a16roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g49.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g53 g1 g51 g1) p)) (a16roles e.1) (a16roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed12 : Universal (edge g49) 30 :=
  SingleCatalog.equal_score ([g49p0] : List (Rule (edge g49))).get a16 15 true (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g49) 30 :=
  LeafCertificates.relabel g49 g49 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @fixed12) (by decide)

def g54 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g55 : Edges 16 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (9,10), (11,12), (13,11), (14,13), (15,13)]

def g56 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (5,6), (7,8), (9,7), (10,9), (11,9)]

def g57 : Edges 8 := [(1,0), (1,2), (3,4), (5,3), (6,5), (7,5)]

def g58 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg58 : Universal (edge g58) 6 :=
  LeafCertificates.relabel g58 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg57 : Universal (edge g57) 9 :=
  combine_pieces g57 g17 g58 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 6 (by exact @boundg17) (by exact @boundg58) (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 13 :=
  combine_pieces g56 g8 g57 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg8) (by exact @boundg57) (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 17 :=
  combine_pieces g55 g8 g56 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg8) (by exact @boundg56) (by decide) (by decide)

def g54p0 : Rule (edge g54) :=
  labelled_rule g54 g55 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg55) (by exact @boundg1) (by decide) (by decide)

noncomputable def a17roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a17 : PortOrder.Rule (edge g54) :=
  PortOrder.labelled g54 (PortOrder.four 3 0 12 0) (PortOrder.four 4 0 13 0) (PortOrder.four 16 0 13 0)
    (PortOrder.forests g53 g1 g56 g1) (PortOrder.four_bounds g53 g1 g56 g1 (by exact @boundg53) (by exact @boundg1) (by exact @boundg56) (by exact @boundg1))
    a17roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g54.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g53 g1 g56 g1) p)) (a17roles e.1) (a17roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed13 : Universal (edge g54) 32 :=
  SingleCatalog.equal_score ([g54p0] : List (Rule (edge g54))).get a17 16 true (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g54) 32 :=
  LeafCertificates.relabel g54 g54 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @fixed13) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow21
