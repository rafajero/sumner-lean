import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer06x02
import Sumner_PortCases01
import Sumner_PortCases09
import Sumner_PortCases15
import Sumner_PortPilotPieces
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow16
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (13,12), (14,13), (15,13)]

def g1 : Edges 0 := []

def g2 : Edges 4 := [(1,0), (1,2), (3,0)]

def g3 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 4 :=
  LeafCertificates.relabel g2 PortBatch.g8 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem boundg3 : Universal (edge g3) 11 :=
  LeafCertificates.relabel g3 PortBatch.g562 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg562) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0)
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

def g4 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (12,13), (14,12), (15,14), (16,14)]

def g5 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (8,6), (9,8), (10,8)]

def g6 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

def g7 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

theorem boundg6 : Universal (edge g6) 8 :=
  LeafCertificates.relabel g6 NearLeaf.g16 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

theorem boundg7 : Universal (edge g7) 8 :=
  LeafCertificates.relabel g7 PortBatch.g847 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg5 : Universal (edge g5) 13 :=
  combine_pieces g5 g6 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

noncomputable def a1roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g4) :=
  PortOrder.labelled g4 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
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

def g8 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g9 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g10 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg10 : Universal (edge g10) 10 :=
  LeafCertificates.relabel g10 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg9 : Universal (edge g9) 15 :=
  combine_pieces g9 g6 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg6) (by exact @boundg10) (by decide) (by decide)

noncomputable def a2roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g8) :=
  PortOrder.labelled g8 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 16 15 0)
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

def g11 : Edges 19 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g12 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (6,9), (10,6), (11,10), (12,10)]

def g13 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (6,5), (7,5)]

theorem boundg13 : Universal (edge g13) 12 :=
  LeafCertificates.relabel g13 PortBatch.g837 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg837) (by decide)

theorem boundg12 : Universal (edge g12) 16 :=
  combine_pieces g12 g13 g6 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg13) (by exact @boundg6) (by decide) (by decide)

noncomputable def a3roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g11) :=
  PortOrder.labelled g11 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 17 16 0)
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

def g14 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (13,12), (13,14), (13,15)]

def g15 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (7,8), (7,9)]

theorem boundg15 : Universal (edge g15) 12 :=
  LeafCertificates.relabel g15 PortBatch.g558 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg558) (by decide)

noncomputable def a4roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g14) :=
  PortOrder.labelled g14 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g2 g15 g1) (PortOrder.four_bounds g1 g2 g15 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg15) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g14.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g15 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg14at30 : Universal (edge g14) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g14))).get ([a4] : List (PortOrder.Rule (edge g14))).get 30 15 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g14) 30 :=
  LeafCertificates.relabel g14 g14 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg14at30) (by decide)

def g16 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (12,13), (14,12), (14,15), (14,16)]

def g17 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (8,6), (8,9), (8,10)]

def g18 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg18 : Universal (edge g18) 8 :=
  LeafCertificates.relabel g18 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg17 : Universal (edge g17) 13 :=
  combine_pieces g17 g6 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg6) (by exact @boundg18) (by decide) (by decide)

noncomputable def a5roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g16) :=
  PortOrder.labelled g16 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g2 g17 g1) (PortOrder.four_bounds g1 g2 g17 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg17) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g16.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g17 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg16at32 : Universal (edge g16) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g16))).get ([a5] : List (PortOrder.Rule (edge g16))).get 32 16 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g16) 32 :=
  LeafCertificates.relabel g16 g16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg16at32) (by decide)

def g19 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g20 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g21 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg21 : Universal (edge g21) 10 :=
  LeafCertificates.relabel g21 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg20 : Universal (edge g20) 15 :=
  combine_pieces g20 g6 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg6) (by exact @boundg21) (by decide) (by decide)

noncomputable def a6roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g19) :=
  PortOrder.labelled g19 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests g1 g2 g20 g1) (PortOrder.four_bounds g1 g2 g20 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg20) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g19.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g20 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg19at34 : Universal (edge g19) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g19))).get ([a6] : List (PortOrder.Rule (edge g19))).get 34 17 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g19) 34 :=
  LeafCertificates.relabel g19 g19 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg19at34) (by decide)

def g22 : Edges 19 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g23 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (6,9), (10,6), (10,11), (10,12)]

def g24 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (5,6), (5,7)]

theorem boundg24 : Universal (edge g24) 12 :=
  LeafCertificates.relabel g24 PendantCases.g56 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PendantCases.boundg56) (by decide)

theorem boundg23 : Universal (edge g23) 16 :=
  combine_pieces g23 g24 g6 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg24) (by exact @boundg6) (by decide) (by decide)

noncomputable def a7roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g22) :=
  PortOrder.labelled g22 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests g1 g2 g23 g1) (PortOrder.four_bounds g1 g2 g23 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg23) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g22.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g23 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg22at36 : Universal (edge g22) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g22))).get ([a7] : List (PortOrder.Rule (edge g22))).get 36 18 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g22) 36 :=
  LeafCertificates.relabel g22 g22 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg22at36) (by decide)

def g25 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (13,12), (14,13), (15,13)]

def g26 : Edges 4 := [(1,0), (2,1), (3,0)]

theorem boundg26 : Universal (edge g26) 4 :=
  LeafCertificates.relabel g26 PortPilot.g29 ([1, 0, 3, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

noncomputable def a8roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g25) :=
  PortOrder.labelled g25 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0)
    (PortOrder.forests g1 g26 g3 g1) (PortOrder.four_bounds g1 g26 g3 g1 (by exact @boundg1) (by exact @boundg26) (by exact @boundg3) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g25.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g26 g3 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg25at30 : Universal (edge g25) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g25))).get ([a8] : List (PortOrder.Rule (edge g25))).get 30 15 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g25) 30 :=
  LeafCertificates.relabel g25 g25 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg25at30) (by decide)

def g27 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (12,13), (14,12), (15,14), (16,14)]

noncomputable def a9roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g27) :=
  PortOrder.labelled g27 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g26 g5 g1) (PortOrder.four_bounds g1 g26 g5 g1 (by exact @boundg1) (by exact @boundg26) (by exact @boundg5) (by exact @boundg1))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g27.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g26 g5 g1) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg27at32 : Universal (edge g27) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g27))).get ([a9] : List (PortOrder.Rule (edge g27))).get 32 16 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g27) 32 :=
  LeafCertificates.relabel g27 g27 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg27at32) (by decide)

def g28 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

noncomputable def a10roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g28) :=
  PortOrder.labelled g28 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests g1 g26 g9 g1) (PortOrder.four_bounds g1 g26 g9 g1 (by exact @boundg1) (by exact @boundg26) (by exact @boundg9) (by exact @boundg1))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g28.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g26 g9 g1) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg28at34 : Universal (edge g28) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g28))).get ([a10] : List (PortOrder.Rule (edge g28))).get 34 17 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g28) 34 :=
  LeafCertificates.relabel g28 g28 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg28at34) (by decide)

def g29 : Edges 19 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

noncomputable def a11roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g29) :=
  PortOrder.labelled g29 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests g1 g26 g12 g1) (PortOrder.four_bounds g1 g26 g12 g1 (by exact @boundg1) (by exact @boundg26) (by exact @boundg12) (by exact @boundg1))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g29.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g26 g12 g1) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg29at36 : Universal (edge g29) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g29))).get ([a11] : List (PortOrder.Rule (edge g29))).get 36 18 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g29) 36 :=
  LeafCertificates.relabel g29 g29 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg29at36) (by decide)

def g30 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (13,12), (13,14), (13,15)]

noncomputable def a12roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g30) :=
  PortOrder.labelled g30 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g26 g15 g1) (PortOrder.four_bounds g1 g26 g15 g1 (by exact @boundg1) (by exact @boundg26) (by exact @boundg15) (by exact @boundg1))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g30.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g26 g15 g1) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg30at30 : Universal (edge g30) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g30))).get ([a12] : List (PortOrder.Rule (edge g30))).get 30 15 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g30) 30 :=
  LeafCertificates.relabel g30 g30 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg30at30) (by decide)

def g31 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (12,13), (14,12), (14,15), (14,16)]

noncomputable def a13roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g31) :=
  PortOrder.labelled g31 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g26 g17 g1) (PortOrder.four_bounds g1 g26 g17 g1 (by exact @boundg1) (by exact @boundg26) (by exact @boundg17) (by exact @boundg1))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g31.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g26 g17 g1) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg31at32 : Universal (edge g31) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g31))).get ([a13] : List (PortOrder.Rule (edge g31))).get 32 16 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g31) 32 :=
  LeafCertificates.relabel g31 g31 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg31at32) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow16
