import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer03x03
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren23
import Sumner_PortCases01
import Sumner_PortCases15
import Sumner_PortPilotPieces
import Sumner_PureSites02
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow11
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,6), (0,11), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (12,1), (13,12), (13,14), (13,15)]

def g1 : Edges 0 := []

def g2 : Edges 3 := []

def g3 : Edges 11 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (8,7), (8,9), (8,10)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 3 :=
  LeafCertificates.relabel g2 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

theorem boundg3 : Universal (edge g3) 13 :=
  LeafCertificates.relabel g3 PureSites.g156 ([1, 2, 3, 4, 5, 6, 0, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg156) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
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

def g4 : Edges 17 := [(0,1), (0,6), (0,11), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g5 : Edges 12 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,8), (9,7), (9,10), (9,11)]

def g6 : Edges 7 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5)]

def g7 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg6 : Universal (edge g6) 12 :=
  LeafCertificates.relabel g6 NearLeaf.g50 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @NearLeaf.boundg50) (by decide)

theorem boundg7 : Universal (edge g7) 7 :=
  LeafCertificates.relabel g7 PortPilot.g64 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg5 : Universal (edge g5) 14 :=
  combine_pieces g5 g6 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    12 7 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

noncomputable def a1roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g4) :=
  PortOrder.labelled g4 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 15 14 0)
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

def g8 : Edges 18 := [(0,1), (0,6), (0,11), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g9 : Edges 13 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g10 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg10 : Universal (edge g10) 8 :=
  LeafCertificates.relabel g10 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg9 : Universal (edge g9) 15 :=
  combine_pieces g9 g6 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    12 8 (by exact @boundg6) (by exact @boundg10) (by decide) (by decide)

noncomputable def a2roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g8) :=
  PortOrder.labelled g8 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 16 15 0)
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

def g11 : Edges 19 := [(0,1), (0,6), (0,11), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (12,1), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g12 : Edges 14 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,8), (7,9), (7,10), (11,7), (11,12), (11,13)]

def g13 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

theorem boundg13 : Universal (edge g13) 10 :=
  LeafCertificates.relabel g13 PendantCases.g648 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg12 : Universal (edge g12) 17 :=
  combine_pieces g12 g6 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 10 (by exact @boundg6) (by exact @boundg13) (by decide) (by decide)

noncomputable def a3roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g11) :=
  PortOrder.labelled g11 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g1 g2 g12 g1) (PortOrder.four_bounds g1 g2 g12 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg12) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g11.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g12 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg11at36 : Universal (edge g11) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g11))).get ([a3] : List (PortOrder.Rule (edge g11))).get 36 18 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g11) 36 :=
  LeafCertificates.relabel g11 g11 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg11at36) (by decide)

def g14 : Edges 16 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (13,12), (14,13), (15,13)]

def g15 : Edges 4 := []

def g16 : Edges 10 := [(0,1), (2,3), (4,3), (5,3), (6,1), (7,6), (8,7), (9,7)]

theorem boundg15 : Universal (edge g15) 4 :=
  LeafCertificates.relabel g15 DeferredCases.g17 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg17) (by decide)

def g17 : Edges 6 := [(0,1), (2,1), (3,2), (4,3), (5,3)]

def g18 : Edges 4 := [(0,1), (2,1), (3,1)]

theorem boundg17 : Universal (edge g17) 8 :=
  LeafCertificates.relabel g17 SingleBranchCases.c799c2a9c2039b151 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @SingleBranchCases.cb2d8d0798cef3c69) (by decide)

theorem boundg18 : Universal (edge g18) 6 :=
  LeafCertificates.relabel g18 DeferredCases.g6 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg16 : Universal (edge g16) 12 :=
  combine_pieces g16 g17 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg17) (by exact @boundg18) (by decide) (by decide)

noncomputable def a4roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g14) :=
  PortOrder.labelled g14 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g15 g16 g1) (PortOrder.four_bounds g1 g15 g16 g1 (by exact @boundg1) (by exact @boundg15) (by exact @boundg16) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g14.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g15 g16 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg14at30 : Universal (edge g14) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g14))).get ([a4] : List (PortOrder.Rule (edge g14))).get 30 15 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g14) 30 :=
  LeafCertificates.relabel g14 g14 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg14at30) (by decide)

def g19 : Edges 17 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (14,12), (15,14), (16,14)]

def g20 : Edges 11 := [(0,1), (2,3), (4,3), (5,3), (6,1), (6,7), (8,6), (9,8), (10,8)]

def g21 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (5,4), (6,4)]

theorem boundg21 : Universal (edge g21) 8 :=
  LeafCertificates.relabel g21 SingleBranchCases.c927cb0b667b04fdf ([3, 2, 0, 1, 4, 5, 6]).get false (by decide) (by decide) (by exact @SingleBranchCases.cdff3f0aed8129e77) (by decide)

theorem boundg20 : Universal (edge g20) 12 :=
  combine_pieces g20 g18 g21 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg18) (by exact @boundg21) (by decide) (by decide)

noncomputable def a5roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g19) :=
  PortOrder.labelled g19 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g1 g15 g20 g1) (PortOrder.four_bounds g1 g15 g20 g1 (by exact @boundg1) (by exact @boundg15) (by exact @boundg20) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g19.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g15 g20 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg19at32 : Universal (edge g19) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g19))).get ([a5] : List (PortOrder.Rule (edge g19))).get 32 16 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g19) 32 :=
  LeafCertificates.relabel g19 g19 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg19at32) (by decide)

def g22 : Edges 18 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g23 : Edges 12 := [(0,1), (2,3), (4,3), (5,3), (6,1), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g24 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,5), (7,5)]

def g25 : Edges 3 := [(1,0), (2,0)]

def g26 : Edges 4 := [(0,1)]

theorem boundg25 : Universal (edge g25) 4 :=
  LeafCertificates.relabel g25 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg26 : Universal (edge g26) 4 :=
  LeafCertificates.relabel g26 DeferredCases.g81 ([3, 1, 0, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg81) (by decide)

def g24p2 : Rule (edge g24) :=
  labelled_rule g24 g25 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg25) (by exact @boundg26) (by decide) (by decide)

def g27 : Edges 2 := []

def g28 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg27 : Universal (edge g27) 2 :=
  LeafCertificates.relabel g27 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg28 : Universal (edge g28) 8 :=
  LeafCertificates.relabel g28 NearLeaf.g16 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

def g24p5 : Rule (edge g24) :=
  labelled_rule g24 g27 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg27) (by exact @boundg28) (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 12 :=
  by_window ([g24p2, g24p5] : List (Rule (edge g24))).get 12 2 4 (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 14 :=
  combine_pieces g23 g24 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 6 (by exact @boundg24) (by exact @boundg18) (by decide) (by decide)

noncomputable def a6roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g22) :=
  PortOrder.labelled g22 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g15 g23 g1) (PortOrder.four_bounds g1 g15 g23 g1 (by exact @boundg1) (by exact @boundg15) (by exact @boundg23) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g22.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g15 g23 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg22at34 : Universal (edge g22) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g22))).get ([a6] : List (PortOrder.Rule (edge g22))).get 34 17 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g22) 34 :=
  LeafCertificates.relabel g22 g22 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg22at34) (by decide)

def g29 : Edges 19 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g30 : Edges 13 := [(0,1), (2,3), (4,3), (5,3), (6,1), (6,7), (6,8), (6,9), (10,6), (11,10), (12,10)]

def g31 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,2), (7,6), (8,6)]

def g32 : Edges 5 := [(0,1)]

theorem boundg32 : Universal (edge g32) 5 :=
  LeafCertificates.relabel g32 DeferredCases.g96 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg96) (by decide)

def g31p2 : Rule (edge g31) :=
  labelled_rule g31 g25 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg25) (by exact @boundg32) (by decide) (by decide)

def g33 : Edges 6 := [(0,1), (2,1), (2,3), (2,4), (2,5)]

theorem boundg33 : Universal (edge g33) 10 :=
  LeafCertificates.relabel g33 NearLeaf.g21 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @NearLeaf.boundg21) (by decide)

def g31p6 : Rule (edge g31) :=
  labelled_rule g31 g27 g33 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg27) (by exact @boundg33) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 14 :=
  by_window ([g31p2, g31p6] : List (Rule (edge g31))).get 14 2 5 (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 15 :=
  combine_pieces g30 g31 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @boundg31) (by exact @boundg18) (by decide) (by decide)

noncomputable def a7roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g29) :=
  PortOrder.labelled g29 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests g1 g15 g30 g1) (PortOrder.four_bounds g1 g15 g30 g1 (by exact @boundg1) (by exact @boundg15) (by exact @boundg30) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g29.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g15 g30 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg29at36 : Universal (edge g29) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g29))).get ([a7] : List (PortOrder.Rule (edge g29))).get 36 18 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g29) 36 :=
  LeafCertificates.relabel g29 g29 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg29at36) (by decide)

def g34 : Edges 16 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (13,12), (13,14), (13,15)]

def g35 : Edges 10 := [(0,1), (2,3), (4,3), (5,3), (6,1), (7,6), (7,8), (7,9)]

def g36 : Edges 6 := [(0,1), (2,1), (3,2), (3,4), (3,5)]

theorem boundg36 : Universal (edge g36) 8 :=
  LeafCertificates.relabel g36 PilotChildren.g862 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

theorem boundg35 : Universal (edge g35) 12 :=
  combine_pieces g35 g36 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg36) (by exact @boundg18) (by decide) (by decide)

noncomputable def a8roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g34) :=
  PortOrder.labelled g34 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g15 g35 g1) (PortOrder.four_bounds g1 g15 g35 g1 (by exact @boundg1) (by exact @boundg15) (by exact @boundg35) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g34.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g15 g35 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg34at30 : Universal (edge g34) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g34))).get ([a8] : List (PortOrder.Rule (edge g34))).get 30 15 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g34) 30 :=
  LeafCertificates.relabel g34 g34 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg34at30) (by decide)

def g37 : Edges 17 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (14,12), (14,15), (14,16)]

def g38 : Edges 11 := [(0,1), (2,3), (4,3), (5,3), (6,1), (6,7), (8,6), (8,9), (8,10)]

def g39 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (4,5), (4,6)]

def g40 : Edges 6 := [(0,1), (2,1), (2,3)]

theorem boundg40 : Universal (edge g40) 6 :=
  LeafCertificates.relabel g40 PortBatch.g15 ([5, 2, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg15) (by decide)

def g39p4 : Rule (edge g39) :=
  labelled_rule g39 g1 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg40) (by decide) (by decide)

def g41 : Edges 3 := [(0,1), (0,2)]

def g42 : Edges 3 := [(0,1)]

theorem boundg41 : Universal (edge g41) 4 :=
  LeafCertificates.relabel g41 g25 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg25) (by decide)

theorem boundg42 : Universal (edge g42) 3 :=
  LeafCertificates.relabel g42 DeferredCases.g82 ([2, 0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg82) (by decide)

def g39p2 : Rule (edge g39) :=
  labelled_rule g39 g41 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg41) (by exact @boundg42) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 10 :=
  by_window ([g39p4, g39p2] : List (Rule (edge g39))).get 10 0 3 (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 13 :=
  combine_pieces g38 g39 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg39) (by exact @boundg18) (by decide) (by decide)

noncomputable def a9roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g37) :=
  PortOrder.labelled g37 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g15 g38 g1) (PortOrder.four_bounds g1 g15 g38 g1 (by exact @boundg1) (by exact @boundg15) (by exact @boundg38) (by exact @boundg1))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g37.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g15 g38 g1) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg37at32 : Universal (edge g37) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g37))).get ([a9] : List (PortOrder.Rule (edge g37))).get 32 16 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g37) 32 :=
  LeafCertificates.relabel g37 g37 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg37at32) (by decide)

def g43 : Edges 18 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g44 : Edges 12 := [(0,1), (2,3), (4,3), (5,3), (6,1), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g45 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (5,6), (5,7)]

def g45p2 : Rule (edge g45) :=
  labelled_rule g45 g41 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg41) (by exact @boundg26) (by decide) (by decide)

def g46 : Edges 7 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg46 : Universal (edge g46) 8 :=
  LeafCertificates.relabel g46 PendantCases.g889 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg889) (by decide)

def g45p5 : Rule (edge g45) :=
  labelled_rule g45 g1 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg46) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 12 :=
  by_window ([g45p2, g45p5] : List (Rule (edge g45))).get 12 0 4 (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 14 :=
  combine_pieces g44 g45 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 6 (by exact @boundg45) (by exact @boundg18) (by decide) (by decide)

noncomputable def a10roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g43) :=
  PortOrder.labelled g43 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g15 g44 g1) (PortOrder.four_bounds g1 g15 g44 g1 (by exact @boundg1) (by exact @boundg15) (by exact @boundg44) (by exact @boundg1))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g43.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g15 g44 g1) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg43at34 : Universal (edge g43) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g43))).get ([a10] : List (PortOrder.Rule (edge g43))).get 34 17 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g43) 34 :=
  LeafCertificates.relabel g43 g43 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg43at34) (by decide)

def g47 : Edges 19 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g48 : Edges 13 := [(0,1), (2,3), (4,3), (5,3), (6,1), (6,7), (6,8), (6,9), (10,6), (10,11), (10,12)]

def g49 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,2), (6,7), (6,8)]

def g49p2 : Rule (edge g49) :=
  labelled_rule g49 g41 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg41) (by exact @boundg32) (by decide) (by decide)

def g50 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (2,5)]

theorem boundg50 : Universal (edge g50) 10 :=
  LeafCertificates.relabel g50 SingleBranchCases.c5558f43bd6e26bd7 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @SingleBranchCases.cf733e81921d71fd7) (by decide)

def g49p6 : Rule (edge g49) :=
  labelled_rule g49 g1 g50 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg50) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 14 :=
  by_window ([g49p2, g49p6] : List (Rule (edge g49))).get 14 0 5 (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 15 :=
  combine_pieces g48 g49 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @boundg49) (by exact @boundg18) (by decide) (by decide)

noncomputable def a11roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g47) :=
  PortOrder.labelled g47 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests g1 g15 g48 g1) (PortOrder.four_bounds g1 g15 g48 g1 (by exact @boundg1) (by exact @boundg15) (by exact @boundg48) (by exact @boundg1))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g47.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g15 g48 g1) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg47at36 : Universal (edge g47) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g47))).get ([a11] : List (PortOrder.Rule (edge g47))).get 36 18 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g47) 36 :=
  LeafCertificates.relabel g47 g47 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg47at36) (by decide)

def g51 : Edges 16 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (13,12), (14,13), (15,13)]

def roottargetg51at30 : Rooting (rev (edge g51)) :=
  ⟨0,([0, 0, 1, 0, 3, 4, 4, 0, 7, 7, 7, 7, 2, 12, 13, 13]).get,([0, 1, 2, 1, 2, 3, 3, 1, 2, 2, 2, 2, 3, 4, 5, 5]).get,rfl,by decide,by decide,by decide⟩

theorem targetg51at30 : Universal (edge g51) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g51) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg51at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case12 : Universal (edge g51) 30 :=
  LeafCertificates.relabel g51 g51 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg51at30) (by decide)

def g52 : Edges 17 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (14,12), (15,14), (16,14)]

def roottargetg52at32 : Rooting (rev (edge g52)) :=
  ⟨0,([0, 0, 1, 0, 3, 4, 4, 0, 7, 7, 7, 7, 2, 12, 12, 14, 14]).get,([0, 1, 2, 1, 2, 3, 3, 1, 2, 2, 2, 2, 3, 4, 4, 5, 5]).get,rfl,by decide,by decide,by decide⟩

theorem targetg52at32 : Universal (edge g52) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g52) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg52at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case13 : Universal (edge g52) 32 :=
  LeafCertificates.relabel g52 g52 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg52at32) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow11
