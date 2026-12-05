import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren12
import Sumner_PortCases02
import Sumner_PortCases04
import Sumner_PortCases05
import Sumner_PortCases06
import Sumner_PortCases09
import Sumner_PortCases11
import Sumner_PortCases15
import Sumner_PortPilotPieces
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow09
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g1 : Edges 0 := []

def g2 : Edges 3 := []

def g3 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 3 :=
  LeafCertificates.relabel g2 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

def g4 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1)]

def g5 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg4 : Universal (edge g4) 12 :=
  LeafCertificates.relabel g4 PortBatch.g540 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg540) (by decide)

theorem boundg5 : Universal (edge g5) 8 :=
  LeafCertificates.relabel g5 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg3 : Universal (edge g3) 15 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    12 8 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 16 15 0)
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

def g6 : Edges 19 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g7 : Edges 14 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,8), (7,9), (7,10), (11,7), (12,11), (13,11)]

def g8 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

theorem boundg8 : Universal (edge g8) 10 :=
  LeafCertificates.relabel g8 PortBatch.g843 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg7 : Universal (edge g7) 17 :=
  combine_pieces g7 g4 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 10 (by exact @boundg4) (by exact @boundg8) (by decide) (by decide)

noncomputable def a1roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g6) :=
  PortOrder.labelled g6 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g1 g2 g7 g1) (PortOrder.four_bounds g1 g2 g7 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg7) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g7 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg6at36 : Universal (edge g6) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g6))).get ([a1] : List (PortOrder.Rule (edge g6))).get 36 18 (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g6) 36 :=
  LeafCertificates.relabel g6 g6 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg6at36) (by decide)

def g9 : Edges 16 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (13,12), (13,14), (13,15)]

def g10 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (8,7), (8,9), (8,10)]

theorem boundg10 : Universal (edge g10) 13 :=
  LeafCertificates.relabel g10 SingleBranchCases.c08e3da87564837ec ([0, 5, 6, 7, 8, 9, 10, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @SingleBranchCases.c739895c025db614e) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g9) :=
  PortOrder.labelled g9 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g2 g10 g1) (PortOrder.four_bounds g1 g2 g10 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg10) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g10 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg9at30 : Universal (edge g9) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g9))).get ([a2] : List (PortOrder.Rule (edge g9))).get 30 15 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g9) 30 :=
  LeafCertificates.relabel g9 g9 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg9at30) (by decide)

def g11 : Edges 17 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g12 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,8), (9,7), (9,10), (9,11)]

def g13 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg13 : Universal (edge g13) 7 :=
  LeafCertificates.relabel g13 PortPilot.g64 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg12 : Universal (edge g12) 14 :=
  combine_pieces g12 g4 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    12 7 (by exact @boundg4) (by exact @boundg13) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g11) :=
  PortOrder.labelled g11 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g2 g12 g1) (PortOrder.four_bounds g1 g2 g12 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg12) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g11.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g12 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg11at32 : Universal (edge g11) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g11))).get ([a3] : List (PortOrder.Rule (edge g11))).get 32 16 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g11) 32 :=
  LeafCertificates.relabel g11 g11 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg11at32) (by decide)

def g14 : Edges 18 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g15 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g16 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg16 : Universal (edge g16) 8 :=
  LeafCertificates.relabel g16 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg15 : Universal (edge g15) 15 :=
  combine_pieces g15 g4 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    12 8 (by exact @boundg4) (by exact @boundg16) (by decide) (by decide)

noncomputable def a4roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g14) :=
  PortOrder.labelled g14 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests g1 g2 g15 g1) (PortOrder.four_bounds g1 g2 g15 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg15) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g14.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g15 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg14at34 : Universal (edge g14) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g14))).get ([a4] : List (PortOrder.Rule (edge g14))).get 34 17 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g14) 34 :=
  LeafCertificates.relabel g14 g14 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg14at34) (by decide)

def g17 : Edges 19 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g18 : Edges 14 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,8), (7,9), (7,10), (11,7), (11,12), (11,13)]

def g19 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

theorem boundg19 : Universal (edge g19) 10 :=
  LeafCertificates.relabel g19 PendantCases.g648 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg18 : Universal (edge g18) 17 :=
  combine_pieces g18 g4 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 10 (by exact @boundg4) (by exact @boundg19) (by decide) (by decide)

noncomputable def a5roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g17) :=
  PortOrder.labelled g17 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g1 g2 g18 g1) (PortOrder.four_bounds g1 g2 g18 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg18) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g17.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g18 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg17at36 : Universal (edge g17) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g17))).get ([a5] : List (PortOrder.Rule (edge g17))).get 36 18 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g17) 36 :=
  LeafCertificates.relabel g17 g17 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg17at36) (by decide)

def g20 : Edges 16 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (13,12), (14,13), (15,13)]

def g21 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0), (8,7), (9,8), (10,8)]

def g22 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0)]

def g23 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg22 : Universal (edge g22) 11 :=
  LeafCertificates.relabel g22 PortBatch.g623 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg623) (by decide)

theorem boundg23 : Universal (edge g23) 5 :=
  LeafCertificates.relabel g23 NearLeaf.g142 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem boundg21 : Universal (edge g21) 12 :=
  combine_pieces g21 g22 g23 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 5 (by exact @boundg22) (by exact @boundg23) (by decide) (by decide)

noncomputable def a6roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g20) :=
  PortOrder.labelled g20 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g2 g21 g1) (PortOrder.four_bounds g1 g2 g21 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg21) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g20.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g21 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg20at30 : Universal (edge g20) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g20))).get ([a6] : List (PortOrder.Rule (edge g20))).get 30 15 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g20) 30 :=
  LeafCertificates.relabel g20 g20 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg20at30) (by decide)

def g24 : Edges 17 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g25 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0), (7,8), (9,7), (10,9), (11,9)]

def g26 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg26 : Universal (edge g26) 6 :=
  LeafCertificates.relabel g26 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg25 : Universal (edge g25) 13 :=
  combine_pieces g25 g22 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    11 6 (by exact @boundg22) (by exact @boundg26) (by decide) (by decide)

noncomputable def a7roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g24) :=
  PortOrder.labelled g24 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g2 g25 g1) (PortOrder.four_bounds g1 g2 g25 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg25) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g24.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g25 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg24at32 : Universal (edge g24) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g24))).get ([a7] : List (PortOrder.Rule (edge g24))).get 32 16 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g24) 32 :=
  LeafCertificates.relabel g24 g24 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg24at32) (by decide)

def g27 : Edges 18 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g28 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg28 : Universal (edge g28) 15 :=
  combine_pieces g28 g22 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    11 8 (by exact @boundg22) (by exact @boundg5) (by decide) (by decide)

noncomputable def a8roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g27) :=
  PortOrder.labelled g27 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests g1 g2 g28 g1) (PortOrder.four_bounds g1 g2 g28 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg28) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g27.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g28 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg27at34 : Universal (edge g27) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g27))).get ([a8] : List (PortOrder.Rule (edge g27))).get 34 17 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g27) 34 :=
  LeafCertificates.relabel g27 g27 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg27at34) (by decide)

def g29 : Edges 16 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (13,12), (13,14), (13,15)]

def g30 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0), (8,7), (8,9), (8,10)]

theorem boundg30 : Universal (edge g30) 13 :=
  LeafCertificates.relabel g30 SingleBranchCases.c2a10e47bc930b2e7 ([0, 5, 6, 7, 8, 9, 10, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @SingleBranchCases.cbccbd63f07f4506b) (by decide)

noncomputable def a9roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g29) :=
  PortOrder.labelled g29 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g2 g30 g1) (PortOrder.four_bounds g1 g2 g30 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg30) (by exact @boundg1))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g29.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g30 g1) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg29at30 : Universal (edge g29) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g29))).get ([a9] : List (PortOrder.Rule (edge g29))).get 30 15 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g29) 30 :=
  LeafCertificates.relabel g29 g29 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg29at30) (by decide)

def g31 : Edges 17 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g32 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0), (7,8), (9,7), (9,10), (9,11)]

theorem boundg32 : Universal (edge g32) 14 :=
  combine_pieces g32 g22 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    11 7 (by exact @boundg22) (by exact @boundg13) (by decide) (by decide)

noncomputable def a10roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g31) :=
  PortOrder.labelled g31 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g2 g32 g1) (PortOrder.four_bounds g1 g2 g32 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg32) (by exact @boundg1))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g31.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g32 g1) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg31at32 : Universal (edge g31) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g31))).get ([a10] : List (PortOrder.Rule (edge g31))).get 32 16 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g31) 32 :=
  LeafCertificates.relabel g31 g31 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg31at32) (by decide)

def g33 : Edges 18 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g34 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

theorem boundg34 : Universal (edge g34) 15 :=
  combine_pieces g34 g22 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    11 8 (by exact @boundg22) (by exact @boundg16) (by decide) (by decide)

noncomputable def a11roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g33) :=
  PortOrder.labelled g33 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests g1 g2 g34 g1) (PortOrder.four_bounds g1 g2 g34 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg34) (by exact @boundg1))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g33.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g34 g1) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg33at34 : Universal (edge g33) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g33))).get ([a11] : List (PortOrder.Rule (edge g33))).get 34 17 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g33) 34 :=
  LeafCertificates.relabel g33 g33 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg33at34) (by decide)

def g35 : Edges 16 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (13,12), (14,13), (15,13)]

def targetg35at30grade : Fin 16 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g36 : Edges 1 := []

theorem boundg36 : Universal (edge g36) 1 :=
  LeafCertificates.relabel g36 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

theorem targetg35at30mid : PortOrder.Middle (edge g35) 30 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g35) targetg35at30grade 30 14 16 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,false,0), (12,1,false,0), (6,0,true,0), (13,12,false,0), (7,6,false,0), (14,13,false,0), (15,13,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g35) (edge g36) targetg35at30grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg36) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g37 : Edges 15 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (12,11), (13,12), (14,12)]

theorem boundg37 : Universal (edge g37) 16 :=
  LeafCertificates.relabel g37 SingleBranchCases.c18a19b75a5104fd3 ([0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.cac0808dc3594e7f7) (by decide)

def g35p1 : Rule (edge g35) :=
  labelled_rule g35 g37 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg37) (by exact @boundg1) (by decide) (by decide)

def g38 : Edges 14 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (11,10), (12,11), (13,11)]

def g39 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,6), (8,6)]

def g40 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg39 : Universal (edge g39) 12 :=
  LeafCertificates.relabel g39 SingleBranchCases.c95db5e0185c2200b ([1, 2, 3, 4, 5, 0, 6, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.cb26d92e7ed5b4bef) (by decide)

theorem boundg40 : Universal (edge g40) 8 :=
  LeafCertificates.relabel g40 DeferredCases.g20 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg20) (by decide)

theorem boundg38 : Universal (edge g38) 17 :=
  combine_pieces g38 g39 g40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 8 (by exact @boundg39) (by exact @boundg40) (by decide) (by decide)

def g35p0 : Rule (edge g35) :=
  labelled_rule g35 g36 g38 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 17 (by exact @boundg36) (by exact @boundg38) (by decide) (by decide)

def g41 : Edges 15 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (10,0), (11,1), (12,11), (13,12), (14,12)]

def g42 : Edges 12 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1), (9,8), (10,9), (11,9)]

noncomputable def middle0grade : Fin 12 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g42) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g42) middle0grade 19 8 9 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,false,0), (8,1,false,0), (6,0,true,0), (9,8,false,0), (10,9,false,0), (11,9,false,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g42) (edge g36) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg36) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g43 : Edges 11 := [(0,5), (2,1), (3,1), (4,1), (6,0), (8,7), (9,8), (10,8)]

def g44 : Edges 4 := [(1,0), (2,0), (3,0)]

def g45 : Edges 7 := [(0,1), (2,0), (4,3), (5,4), (6,4)]

theorem boundg44 : Universal (edge g44) 6 :=
  LeafCertificates.relabel g44 DeferredCases.g6 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg45 : Universal (edge g45) 7 :=
  LeafCertificates.relabel g45 PortBatch.g103 ([0, 6, 1, 5, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg103) (by decide)

theorem boundg43 : Universal (edge g43) 11 :=
  combine_pieces g43 g44 g45 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 7 (by exact @boundg44) (by exact @boundg45) (by decide) (by decide)

def g42p1 : Rule (edge g42) :=
  labelled_rule g42 g43 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg43) (by exact @boundg1) (by decide) (by decide)

def g46 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (6,0), (7,6), (8,7), (9,7)]

theorem boundg46 : Universal (edge g46) 12 :=
  LeafCertificates.relabel g46 SingleBranchCases.c18e0e0820c91adb1 ([1, 2, 3, 4, 5, 9, 0, 6, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.c7ed3b3988baa7d4a) (by decide)

def g42p0 : Rule (edge g42) :=
  labelled_rule g42 g36 g46 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @boundg36) (by exact @boundg46) (by decide) (by decide)

def g47 : Edges 8 := [(0,1), (0,2), (3,0), (4,1), (5,4), (6,5), (7,5)]

theorem boundg47 : Universal (edge g47) 10 :=
  LeafCertificates.relabel g47 SingleBranchCases.ca8c551f3062e9dd4 ([2, 1, 3, 4, 0, 5, 6, 7]).get false (by decide) (by decide) (by exact @SingleBranchCases.c4a9abb9c7614ad76) (by decide)

def g42p2 : Rule (edge g42) :=
  labelled_rule g42 g2 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @boundg2) (by exact @boundg47) (by decide) (by decide)

def g48 : Edges 11 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,0), (7,1), (8,7), (9,8), (10,8)]

noncomputable def middle1grade : Fin 11 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g48) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g48) middle1grade 17 7 8 {0}
    [(1,0,true,0), (5,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,false,0), (4,2,false,0), (8,7,false,0), (9,8,false,0), (10,8,false,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g48) (edge g36) middle1grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg36) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g49 : Edges 10 := [(0,4), (2,1), (3,1), (5,0), (7,6), (8,7), (9,7)]

def g50 : Edges 3 := [(1,0), (2,0)]

theorem boundg50 : Universal (edge g50) 4 :=
  LeafCertificates.relabel g50 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg49 : Universal (edge g49) 10 :=
  combine_pieces g49 g50 g45 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    4 7 (by exact @boundg50) (by exact @boundg45) (by decide) (by decide)

def g48p1 : Rule (edge g48) :=
  labelled_rule g48 g49 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg49) (by exact @boundg1) (by decide) (by decide)

def g51 : Edges 9 := [(1,0), (2,1), (3,1), (5,0), (6,5), (7,6), (8,6)]

def g52 : Edges 8 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,5), (7,5)]

theorem boundg52 : Universal (edge g52) 10 :=
  LeafCertificates.relabel g52 SingleBranchCases.c0185da79f2aaf14b ([1, 2, 3, 4, 0, 5, 6, 7]).get false (by decide) (by decide) (by exact @SingleBranchCases.c7b7948655754d5b4) (by decide)

theorem boundg51 : Universal (edge g51) 10 :=
  combine_pieces g51 g52 g36 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @boundg52) (by exact @boundg36) (by decide) (by decide)

def g48p0 : Rule (edge g48) :=
  labelled_rule g48 g36 g51 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 10 (by exact @boundg36) (by exact @boundg51) (by decide) (by decide)

def g53 : Edges 10 := [(0,1), (0,4), (2,1), (3,2), (5,0), (6,1), (7,6), (8,7), (9,7)]

def g54 : Edges 8 := [(1,0), (2,1), (4,0), (5,4), (6,5), (7,5)]

theorem boundg54 : Universal (edge g54) 8 :=
  LeafCertificates.relabel g54 SingleBranchCases.c8d34914092748df0 ([1, 2, 3, 7, 0, 4, 5, 6]).get false (by decide) (by decide) (by exact @SingleBranchCases.c372bb3f2c403cc77) (by decide)

def g53p0 : Rule (edge g53) :=
  labelled_rule g53 g36 g54 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg36) (by exact @boundg54) (by decide) (by decide)

def g55 : Edges 9 := [(0,1), (0,3), (2,1), (4,0), (5,1), (6,5), (7,6), (8,6)]

def g56 : Edges 7 := [(1,0), (3,0), (4,3), (5,4), (6,4)]

theorem boundg56 : Universal (edge g56) 8 :=
  LeafCertificates.relabel g56 SingleBranchCases.cc484b01b03f3721b ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @SingleBranchCases.c016006dc06040beb) (by decide)

def g55p0 : Rule (edge g55) :=
  labelled_rule g55 g36 g56 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 8 (by exact @boundg36) (by exact @boundg56) (by decide) (by decide)

def g57 : Edges 5 := [(0,1), (0,3), (2,1), (4,0)]

theorem boundg57 : Universal (edge g57) 5 :=
  LeafCertificates.relabel g57 PortBatch.g314 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

def g55p5 : Rule (edge g55) :=
  labelled_rule g55 g50 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg50) (by exact @boundg57) (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 12 :=
  by_window ([g55p0, g55p5] : List (Rule (edge g55))).get 12 1 5 (by decide) (by decide)

def g53p3 : Rule (edge g53) :=
  labelled_rule g53 g1 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg1) (by exact @boundg55) (by decide) (by decide)

def g58 : Edges 6 := [(0,1), (0,4), (2,1), (3,2), (5,0)]

theorem boundg58 : Universal (edge g58) 7 :=
  LeafCertificates.relabel g58 PortBatch.g315 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg315) (by decide)

def g53p6 : Rule (edge g53) :=
  labelled_rule g53 g50 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg50) (by exact @boundg58) (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 14 :=
  by_window ([g53p0, g53p3, g53p6] : List (Rule (edge g53))).get 14 0 7 (by decide) (by decide)

def g48p3 : Rule (edge g48) :=
  labelled_rule g48 g1 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg1) (by exact @boundg53) (by decide) (by decide)

def g59 : Edges 7 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,0)]

theorem boundg59 : Universal (edge g59) 9 :=
  LeafCertificates.relabel g59 PortBatch.g376 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg376) (by decide)

def g48p7 : Rule (edge g48) :=
  labelled_rule g48 g50 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg50) (by exact @boundg59) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 17 :=
  ScoreSeed.by_scores ([g48p1, g48p0, g48p3, g48p7] : List (Rule (edge g48))).get 17 7 8 (by decide) middle1

def g42p3 : Rule (edge g42) :=
  labelled_rule g42 g1 g48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 17 (by exact @boundg1) (by exact @boundg48) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 19 :=
  ScoreSeed.by_scores ([g42p1, g42p0, g42p2, g42p3] : List (Rule (edge g42))).get 19 8 9 (by decide) middle0

theorem boundg41 : Universal (edge g41) 19 :=
  combine_pieces g41 g42 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 3 (by exact @boundg42) (by exact @boundg2) (by decide) (by decide)

def g35p7 : Rule (edge g35) :=
  labelled_rule g35 g1 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @boundg1) (by exact @boundg41) (by decide) (by decide)

theorem targetg35at30 : Universal (edge g35) 30 :=
  ScoreSeed.by_scores ([g35p1, g35p0, g35p7] : List (Rule (edge g35))).get 30 14 16 (by decide) targetg35at30mid

theorem case12 : Universal (edge g35) 30 :=
  LeafCertificates.relabel g35 g35 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg35at30) (by decide)

def g60 : Edges 17 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g61 : Edges 16 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (11,12), (13,11), (14,13), (15,13)]

def g62 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (7,6), (8,6)]

theorem boundg62 : Universal (edge g62) 10 :=
  LeafCertificates.relabel g62 PilotChildren.g462 ([3, 4, 5, 6, 0, 7, 1, 2, 8]).get true (by decide) (by decide) (by exact @PilotChildren.boundg462) (by decide)

theorem boundg61 : Universal (edge g61) 17 :=
  combine_pieces g61 g22 g62 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    11 10 (by exact @boundg22) (by exact @boundg62) (by decide) (by decide)

def g60p1 : Rule (edge g60) :=
  labelled_rule g60 g61 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg61) (by exact @boundg1) (by decide) (by decide)

noncomputable def a12roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 5 9 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 9)⟩, .inr ⟨(true,false),(1 : Fin 9)⟩, .inr ⟨(true,false),(2 : Fin 9)⟩, .inr ⟨(true,false),(3 : Fin 9)⟩, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(true,false),(4 : Fin 9)⟩, .inr ⟨(true,false),(5 : Fin 9)⟩, .inr ⟨(true,false),(6 : Fin 9)⟩, .inr ⟨(true,false),(7 : Fin 9)⟩, .inr ⟨(true,false),(8 : Fin 9)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g60) :=
  PortOrder.labelled g60 (PortOrder.four 1 5 9 0) (PortOrder.four 1 8 10 0) (PortOrder.four 15 8 15 0)
    (PortOrder.forests g36 g40 g62 g1) (PortOrder.four_bounds g36 g40 g62 g1 (by exact @boundg36) (by exact @boundg40) (by exact @boundg62) (by exact @boundg1))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g60.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g36 g40 g62 g1) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed13 : Universal (edge g60) 32 :=
  SingleCatalog.equal_score ([g60p1] : List (Rule (edge g60))).get a12 16 true (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g60) 32 :=
  LeafCertificates.relabel g60 g60 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @fixed13) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow09
