import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren02
import Sumner_PilotChildren12
import Sumner_PortCases06
import Sumner_PortCases15
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer06x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow43
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g1 : Edges 0 := []

def g2 : Edges 3 := [(1,0), (2,0)]

def g3 : Edges 12 := [(1,0), (1,2), (4,3), (5,3), (6,3), (7,8), (9,7), (9,10), (9,11)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 4 :=
  LeafCertificates.relabel g2 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

def g4 : Edges 4 := [(1,0), (2,0), (3,0)]

def g5 : Edges 8 := [(1,0), (1,2), (3,4), (5,3), (5,6), (5,7)]

theorem boundg4 : Universal (edge g4) 6 :=
  LeafCertificates.relabel g4 DeferredCases.g6 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg5 : Universal (edge g5) 9 :=
  LeafCertificates.relabel g5 PureSites.g1500 ([0, 1, 2, 5, 6, 4, 3, 7]).get true (by decide) (by decide) (by exact @PureSites.boundg1500) (by decide)

theorem boundg3 : Universal (edge g3) 13 :=
  combine_pieces g3 g4 g5 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g1 g2 g3 g1) (PortOrder.four_bounds g1 g2 g3 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg3) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g3 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g6 : Edges 2 := [(0,1)]

def g7 : Edges 13 := [(0,1), (2,1), (3,1), (5,4), (6,4), (7,4), (8,9), (10,8), (10,11), (10,12)]

theorem boundg6 : Universal (edge g6) 2 :=
  LeafCertificates.relabel g6 DeferredCases.g3 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

def g8 : Edges 4 := [(0,1), (2,1), (3,1)]

def g9 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (6,7), (6,8)]

theorem boundg8 : Universal (edge g8) 6 :=
  LeafCertificates.relabel g8 g4 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg4) (by decide)

theorem boundg9 : Universal (edge g9) 11 :=
  LeafCertificates.relabel g9 PureSites.g1363 ([6, 5, 7, 8, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1363) (by decide)

theorem boundg7 : Universal (edge g7) 15 :=
  combine_pieces g7 g8 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

noncomputable def a1roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 2 0 13 0) (PortOrder.four 2 0 15 0) (PortOrder.four 15 0 15 0)
    (PortOrder.forests g6 g1 g7 g1) (PortOrder.four_bounds g6 g1 g7 g1 (by exact @boundg6) (by exact @boundg1) (by exact @boundg7) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g1 g7 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg0at32 : Universal (edge g0) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g0))).get ([a0, a1] : List (PortOrder.Rule (edge g0))).get 32 16 (by decide) (by decide) (by decide)

theorem case0 : Universal (edge g0) 32 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg0at32) (by decide)

def g10 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g11 : Edges 13 := [(1,0), (1,2), (4,3), (5,3), (6,3), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g12 : Edges 9 := [(1,0), (1,2), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g13 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

def g14 : Edges 3 := [(1,0), (1,2)]

theorem boundg13 : Universal (edge g13) 8 :=
  LeafCertificates.relabel g13 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg14 : Universal (edge g14) 4 :=
  LeafCertificates.relabel g14 g2 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg2) (by decide)

theorem boundg12 : Universal (edge g12) 10 :=
  combine_pieces g12 g13 g14 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 14 :=
  combine_pieces g11 g4 g12 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg4) (by exact @boundg12) (by decide) (by decide)

noncomputable def a2roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g10) :=
  PortOrder.labelled g10 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests g1 g2 g11 g1) (PortOrder.four_bounds g1 g2 g11 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg11) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g10.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g11 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g15 : Edges 14 := [(0,1), (2,1), (3,1), (5,4), (6,4), (7,4), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g16 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg16 : Universal (edge g16) 12 :=
  combine_pieces g16 g4 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg4) (by exact @boundg13) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 16 :=
  combine_pieces g15 g8 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg8) (by exact @boundg16) (by decide) (by decide)

noncomputable def a3roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g10) :=
  PortOrder.labelled g10 (PortOrder.four 2 0 14 0) (PortOrder.four 2 0 16 0) (PortOrder.four 16 0 16 0)
    (PortOrder.forests g6 g1 g15 g1) (PortOrder.four_bounds g6 g1 g15 g1 (by exact @boundg6) (by exact @boundg1) (by exact @boundg15) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g10.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g1 g15 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg10at34 : Universal (edge g10) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g10))).get ([a2, a3] : List (PortOrder.Rule (edge g10))).get 34 17 (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g10) 34 :=
  LeafCertificates.relabel g10 g10 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg10at34) (by decide)

def g17 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (13,12), (14,13), (15,13)]

def g18 : Edges 2 := [(1,0)]

def g19 : Edges 12 := [(1,0), (1,2), (1,3), (4,5), (4,6), (4,7), (9,8), (10,9), (11,9)]

theorem boundg18 : Universal (edge g18) 2 :=
  LeafCertificates.relabel g18 g6 ([1, 0]).get false (by decide) (by decide) (by exact @boundg6) (by decide)

def g20 : Edges 4 := [(1,0), (1,2), (1,3)]

def g21 : Edges 8 := [(0,1), (0,2), (0,3), (5,4), (6,5), (7,5)]

theorem boundg20 : Universal (edge g20) 6 :=
  LeafCertificates.relabel g20 g8 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg8) (by decide)

theorem boundg21 : Universal (edge g21) 9 :=
  LeafCertificates.relabel g21 PilotChildren.g66 ([2, 3, 4, 5, 1, 0, 6, 7]).get false (by decide) (by decide) (by exact @PilotChildren.boundg66) (by decide)

theorem boundg19 : Universal (edge g19) 13 :=
  combine_pieces g19 g20 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg20) (by exact @boundg21) (by decide) (by decide)

noncomputable def a4roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g17) :=
  PortOrder.labelled g17 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g18 g19 g1) (PortOrder.four_bounds g1 g18 g19 g1 (by exact @boundg1) (by exact @boundg18) (by exact @boundg19) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g17.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g18 g19 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg17at30 : Universal (edge g17) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g17))).get ([a4] : List (PortOrder.Rule (edge g17))).get 30 15 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g17) 30 :=
  LeafCertificates.relabel g17 g17 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg17at30) (by decide)

def g22 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g23 : Edges 13 := [(1,0), (1,2), (1,3), (4,5), (4,6), (4,7), (8,9), (10,8), (11,10), (12,10)]

def g24 : Edges 9 := [(0,1), (0,2), (0,3), (4,5), (6,4), (7,6), (8,6)]

theorem boundg24 : Universal (edge g24) 10 :=
  LeafCertificates.relabel g24 PortBatch.g341 ([3, 4, 5, 6, 1, 2, 0, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg341) (by decide)

theorem boundg23 : Universal (edge g23) 14 :=
  combine_pieces g23 g20 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg20) (by exact @boundg24) (by decide) (by decide)

noncomputable def a5roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g22) :=
  PortOrder.labelled g22 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g18 g23 g1) (PortOrder.four_bounds g1 g18 g23 g1 (by exact @boundg1) (by exact @boundg18) (by exact @boundg23) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g22.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g18 g23 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg22at32 : Universal (edge g22) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g22))).get ([a5] : List (PortOrder.Rule (edge g22))).get 32 16 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g22) 32 :=
  LeafCertificates.relabel g22 g22 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg22at32) (by decide)

def g25 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g26 : Edges 14 := [(1,0), (1,2), (1,3), (4,5), (4,6), (4,7), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g27 : Edges 10 := [(0,1), (0,2), (0,3), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g28 : Edges 4 := [(0,1), (0,2), (0,3)]

def g29 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg28 : Universal (edge g28) 6 :=
  LeafCertificates.relabel g28 g20 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg20) (by decide)

theorem boundg29 : Universal (edge g29) 8 :=
  LeafCertificates.relabel g29 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg27 : Universal (edge g27) 12 :=
  combine_pieces g27 g28 g29 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg28) (by exact @boundg29) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 16 :=
  combine_pieces g26 g20 g27 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg20) (by exact @boundg27) (by decide) (by decide)

noncomputable def a6roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g25) :=
  PortOrder.labelled g25 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g18 g26 g1) (PortOrder.four_bounds g1 g18 g26 g1 (by exact @boundg1) (by exact @boundg18) (by exact @boundg26) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g25.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g18 g26 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg25at34 : Universal (edge g25) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g25))).get ([a6] : List (PortOrder.Rule (edge g25))).get 34 17 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g25) 34 :=
  LeafCertificates.relabel g25 g25 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg25at34) (by decide)

def g30 : Edges 19 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g31 : Edges 15 := [(1,0), (1,2), (1,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (12,8), (13,12), (14,12)]

def g32 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

def g33 : Edges 8 := [(1,0), (1,2), (1,3), (4,5), (4,6), (4,7)]

theorem boundg32 : Universal (edge g32) 10 :=
  LeafCertificates.relabel g32 PortBatch.g843 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg33 : Universal (edge g33) 10 :=
  LeafCertificates.relabel g33 NearLeaf.g11 ([0, 1, 2, 3, 5, 4, 6, 7]).get false (by decide) (by decide) (by exact @NearLeaf.boundg11) (by decide)

theorem boundg31 : Universal (edge g31) 17 :=
  combine_pieces g31 g32 g33 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg32) (by exact @boundg33) (by decide) (by decide)

noncomputable def a7roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g30) :=
  PortOrder.labelled g30 (PortOrder.four 0 2 15 0) (PortOrder.four 0 2 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g1 g18 g31 g1) (PortOrder.four_bounds g1 g18 g31 g1 (by exact @boundg1) (by exact @boundg18) (by exact @boundg31) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g30.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g18 g31 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg30at36 : Universal (edge g30) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g30))).get ([a7] : List (PortOrder.Rule (edge g30))).get 36 18 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g30) 36 :=
  LeafCertificates.relabel g30 g30 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg30at36) (by decide)

def g34 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (13,12), (13,14), (13,15)]

theorem case6 : Universal (edge g34) 30 :=
  LeafCertificates.relabel g34 SingleBranchCases.c597e657dea76ce78 ([1, 2, 3, 4, 5, 10, 11, 12, 0, 13, 14, 15, 6, 7, 8, 9]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.cf20e76afe86fc944) (by decide)

def g35 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g36 : Edges 13 := [(1,0), (1,2), (1,3), (4,5), (4,6), (4,7), (8,9), (10,8), (10,11), (10,12)]

def g37 : Edges 9 := [(0,1), (0,2), (0,3), (4,5), (6,4), (6,7), (6,8)]

theorem boundg37 : Universal (edge g37) 11 :=
  LeafCertificates.relabel g37 NearLeaf.g131 ([5, 4, 6, 7, 0, 8, 1, 2, 3]).get false (by decide) (by decide) (by exact @NearLeaf.boundg131) (by decide)

theorem boundg36 : Universal (edge g36) 15 :=
  combine_pieces g36 g20 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg20) (by exact @boundg37) (by decide) (by decide)

noncomputable def a8roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g35) :=
  PortOrder.labelled g35 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g18 g36 g1) (PortOrder.four_bounds g1 g18 g36 g1 (by exact @boundg1) (by exact @boundg18) (by exact @boundg36) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g35.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g18 g36 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg35at32 : Universal (edge g35) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g35))).get ([a8] : List (PortOrder.Rule (edge g35))).get 32 16 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g35) 32 :=
  LeafCertificates.relabel g35 g35 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg35at32) (by decide)

def g38 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g39 : Edges 14 := [(1,0), (1,2), (1,3), (4,5), (4,6), (4,7), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g40 : Edges 10 := [(0,1), (0,2), (0,3), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg40 : Universal (edge g40) 12 :=
  combine_pieces g40 g28 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg28) (by exact @boundg13) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 16 :=
  combine_pieces g39 g20 g40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg20) (by exact @boundg40) (by decide) (by decide)

noncomputable def a9roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g38) :=
  PortOrder.labelled g38 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g18 g39 g1) (PortOrder.four_bounds g1 g18 g39 g1 (by exact @boundg1) (by exact @boundg18) (by exact @boundg39) (by exact @boundg1))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g38.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g18 g39 g1) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg38at34 : Universal (edge g38) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g38))).get ([a9] : List (PortOrder.Rule (edge g38))).get 34 17 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g38) 34 :=
  LeafCertificates.relabel g38 g38 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg38at34) (by decide)

def g41 : Edges 19 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g42 : Edges 15 := [(1,0), (1,2), (1,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (12,8), (12,13), (12,14)]

def g43 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

theorem boundg43 : Universal (edge g43) 10 :=
  LeafCertificates.relabel g43 PendantCases.g648 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg42 : Universal (edge g42) 17 :=
  combine_pieces g42 g43 g33 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg43) (by exact @boundg33) (by decide) (by decide)

noncomputable def a10roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g41) :=
  PortOrder.labelled g41 (PortOrder.four 0 2 15 0) (PortOrder.four 0 2 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g1 g18 g42 g1) (PortOrder.four_bounds g1 g18 g42 g1 (by exact @boundg1) (by exact @boundg18) (by exact @boundg42) (by exact @boundg1))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g41.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g18 g42 g1) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg41at36 : Universal (edge g41) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g41))).get ([a10] : List (PortOrder.Rule (edge g41))).get 36 18 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g41) 36 :=
  LeafCertificates.relabel g41 g41 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg41at36) (by decide)

def g44 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (13,12), (14,13), (15,13)]

def g45 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,4), (9,8), (10,9), (11,9)]

theorem boundg45 : Universal (edge g45) 13 :=
  LeafCertificates.relabel g45 SingleBranchCases.c56badc2c619df6ed ([0, 8, 9, 10, 4, 5, 6, 7, 11, 1, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.cecb7285ce531ad4d) (by decide)

noncomputable def a11roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g44) :=
  PortOrder.labelled g44 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g18 g45 g1) (PortOrder.four_bounds g1 g18 g45 g1 (by exact @boundg1) (by exact @boundg18) (by exact @boundg45) (by exact @boundg1))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g44.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g18 g45 g1) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg44at30 : Universal (edge g44) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g44))).get ([a11] : List (PortOrder.Rule (edge g44))).get 30 15 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g44) 30 :=
  LeafCertificates.relabel g44 g44 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg44at30) (by decide)

def g46 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g47 : Edges 13 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,4), (8,9), (10,8), (11,10), (12,10)]

def g48 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (7,6), (8,6)]

theorem boundg48 : Universal (edge g48) 10 :=
  LeafCertificates.relabel g48 PilotChildren.g462 ([3, 4, 5, 6, 0, 7, 1, 2, 8]).get true (by decide) (by decide) (by exact @PilotChildren.boundg462) (by decide)

theorem boundg47 : Universal (edge g47) 14 :=
  combine_pieces g47 g20 g48 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg20) (by exact @boundg48) (by decide) (by decide)

noncomputable def a12roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g46) :=
  PortOrder.labelled g46 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g18 g47 g1) (PortOrder.four_bounds g1 g18 g47 g1 (by exact @boundg1) (by exact @boundg18) (by exact @boundg47) (by exact @boundg1))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g46.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g18 g47 g1) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg46at32 : Universal (edge g46) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g46))).get ([a12] : List (PortOrder.Rule (edge g46))).get 32 16 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g46) 32 :=
  LeafCertificates.relabel g46 g46 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg46at32) (by decide)

def g49 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g50 : Edges 14 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,4), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g51 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

theorem boundg51 : Universal (edge g51) 12 :=
  LeafCertificates.relabel g51 g27 ([0, 1, 2, 3, 7, 8, 9, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg27) (by decide)

theorem boundg50 : Universal (edge g50) 16 :=
  combine_pieces g50 g20 g51 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg20) (by exact @boundg51) (by decide) (by decide)

noncomputable def a13roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g49) :=
  PortOrder.labelled g49 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g18 g50 g1) (PortOrder.four_bounds g1 g18 g50 g1 (by exact @boundg1) (by exact @boundg18) (by exact @boundg50) (by exact @boundg1))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g49.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g18 g50 g1) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg49at34 : Universal (edge g49) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g49))).get ([a13] : List (PortOrder.Rule (edge g49))).get 34 17 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g49) 34 :=
  LeafCertificates.relabel g49 g49 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg49at34) (by decide)

def g52 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (13,12), (13,14), (13,15)]

theorem case13 : Universal (edge g52) 30 :=
  LeafCertificates.relabel g52 SingleBranchCases.c9c8008e588f0271f ([0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 5, 6, 7, 8]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.ca2bd9555625621d4) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow43
