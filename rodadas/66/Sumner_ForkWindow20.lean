import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer06x02
import Sumner_PortCases04
import Sumner_PortCases06
import Sumner_PortCases07
import Sumner_PortCases12
import Sumner_PortCases15
import Sumner_PureSitesLayer02x04
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow20
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g1 : Edges 0 := []

def g2 : Edges 3 := [(1,0), (2,0)]

def g3 : Edges 13 := [(0,1), (2,1), (3,1), (5,4), (5,6), (7,8), (7,9), (10,7), (10,11), (10,12)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 4 :=
  LeafCertificates.relabel g2 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

def g4 : Edges 4 := [(0,1), (2,1), (3,1)]

def g5 : Edges 9 := [(1,0), (1,2), (3,4), (3,5), (6,3), (6,7), (6,8)]

theorem boundg4 : Universal (edge g4) 6 :=
  LeafCertificates.relabel g4 DeferredCases.g6 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

def g6 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

def g7 : Edges 3 := [(1,0), (1,2)]

theorem boundg6 : Universal (edge g6) 8 :=
  LeafCertificates.relabel g6 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg7 : Universal (edge g7) 4 :=
  LeafCertificates.relabel g7 g2 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg2) (by decide)

theorem boundg5 : Universal (edge g5) 10 :=
  combine_pieces g5 g6 g7 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 14 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests g1 g2 g3 g1) (PortOrder.four_bounds g1 g2 g3 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg3) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g3 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g8 : Edges 2 := [(0,1)]

def g9 : Edges 14 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (8,10), (11,8), (11,12), (11,13)]

theorem boundg8 : Universal (edge g8) 2 :=
  LeafCertificates.relabel g8 DeferredCases.g3 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

def g10 : Edges 10 := [(0,1), (2,1), (3,1), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg10 : Universal (edge g10) 12 :=
  combine_pieces g10 g4 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg4) (by exact @boundg6) (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 16 :=
  combine_pieces g9 g4 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg4) (by exact @boundg10) (by decide) (by decide)

noncomputable def a1roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 2 0 14 0) (PortOrder.four 2 0 16 0) (PortOrder.four 16 0 16 0)
    (PortOrder.forests g8 g1 g9 g1) (PortOrder.four_bounds g8 g1 g9 g1 (by exact @boundg8) (by exact @boundg1) (by exact @boundg9) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g1 g9 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg0at34 : Universal (edge g0) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g0))).get ([a0, a1] : List (PortOrder.Rule (edge g0))).get 34 17 (by decide) (by decide) (by decide)

theorem case0 : Universal (edge g0) 34 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg0at34) (by decide)

def g11 : Edges 19 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g12 : Edges 14 := [(0,1), (2,1), (3,1), (5,4), (5,6), (7,8), (7,9), (7,10), (11,7), (11,12), (11,13)]

def g13 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

def g14 : Edges 7 := [(0,1), (2,1), (3,1), (5,4), (5,6)]

theorem boundg13 : Universal (edge g13) 10 :=
  LeafCertificates.relabel g13 PendantCases.g648 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg14 : Universal (edge g14) 8 :=
  LeafCertificates.relabel g14 PortBatch.g652 ([0, 1, 2, 3, 5, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem boundg12 : Universal (edge g12) 15 :=
  combine_pieces g12 g13 g14 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

noncomputable def a2roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g11) :=
  PortOrder.labelled g11 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests g1 g2 g12 g1) (PortOrder.four_bounds g1 g2 g12 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg12) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g11.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g12 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g15 : Edges 15 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (8,10), (8,11), (12,8), (12,13), (12,14)]

def g16 : Edges 8 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5)]

theorem boundg16 : Universal (edge g16) 10 :=
  LeafCertificates.relabel g16 NearLeaf.g11 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @NearLeaf.boundg11) (by decide)

theorem boundg15 : Universal (edge g15) 17 :=
  combine_pieces g15 g13 g16 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg13) (by exact @boundg16) (by decide) (by decide)

noncomputable def a3roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g11) :=
  PortOrder.labelled g11 (PortOrder.four 2 0 15 0) (PortOrder.four 2 0 17 0) (PortOrder.four 17 0 17 0)
    (PortOrder.forests g8 g1 g15 g1) (PortOrder.four_bounds g8 g1 g15 g1 (by exact @boundg8) (by exact @boundg1) (by exact @boundg15) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g11.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g1 g15 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg11at36 : Universal (edge g11) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g11))).get ([a2, a3] : List (PortOrder.Rule (edge g11))).get 36 18 (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g11) 36 :=
  LeafCertificates.relabel g11 g11 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg11at36) (by decide)

def g17 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (13,12), (14,13), (15,13)]

def g18 : Edges 2 := [(1,0)]

def g19 : Edges 12 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (10,9), (11,9)]

theorem boundg18 : Universal (edge g18) 2 :=
  LeafCertificates.relabel g18 g8 ([1, 0]).get false (by decide) (by decide) (by exact @boundg8) (by decide)

theorem boundg19 : Universal (edge g19) 13 :=
  LeafCertificates.relabel g19 SingleBranchCases.c56badc2c619df6ed ([5, 4, 6, 7, 0, 8, 9, 10, 11, 1, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.cecb7285ce531ad4d) (by decide)

noncomputable def a4roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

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

def g20 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g21 : Edges 13 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (10,8), (11,10), (12,10)]

def g22 : Edges 9 := [(1,0), (1,2), (1,3), (4,5), (6,4), (7,6), (8,6)]

theorem boundg22 : Universal (edge g22) 10 :=
  LeafCertificates.relabel g22 PortBatch.g341 ([4, 3, 5, 6, 1, 2, 0, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg341) (by decide)

theorem boundg21 : Universal (edge g21) 14 :=
  combine_pieces g21 g4 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg4) (by exact @boundg22) (by decide) (by decide)

noncomputable def a5roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g20) :=
  PortOrder.labelled g20 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g18 g21 g1) (PortOrder.four_bounds g1 g18 g21 g1 (by exact @boundg1) (by exact @boundg18) (by exact @boundg21) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g20.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g18 g21 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg20at32 : Universal (edge g20) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g20))).get ([a5] : List (PortOrder.Rule (edge g20))).get 32 16 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g20) 32 :=
  LeafCertificates.relabel g20 g20 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg20at32) (by decide)

def g23 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g24 : Edges 14 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g25 : Edges 10 := [(1,0), (1,2), (1,3), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g26 : Edges 4 := [(1,0), (1,2), (1,3)]

def g27 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg26 : Universal (edge g26) 6 :=
  LeafCertificates.relabel g26 g4 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg4) (by decide)

theorem boundg27 : Universal (edge g27) 8 :=
  LeafCertificates.relabel g27 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg25 : Universal (edge g25) 12 :=
  combine_pieces g25 g26 g27 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg26) (by exact @boundg27) (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 16 :=
  combine_pieces g24 g4 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg4) (by exact @boundg25) (by decide) (by decide)

noncomputable def a6roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g23) :=
  PortOrder.labelled g23 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g18 g24 g1) (PortOrder.four_bounds g1 g18 g24 g1 (by exact @boundg1) (by exact @boundg18) (by exact @boundg24) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g23.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g18 g24 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg23at34 : Universal (edge g23) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g23))).get ([a6] : List (PortOrder.Rule (edge g23))).get 34 17 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g23) 34 :=
  LeafCertificates.relabel g23 g23 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg23at34) (by decide)

def g28 : Edges 19 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g29 : Edges 15 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (8,10), (8,11), (12,8), (13,12), (14,12)]

def g30 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

def g31 : Edges 8 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7)]

theorem boundg30 : Universal (edge g30) 10 :=
  LeafCertificates.relabel g30 PortBatch.g843 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg31 : Universal (edge g31) 10 :=
  LeafCertificates.relabel g31 PureSites.g1989 ([4, 5, 6, 7, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg1989) (by decide)

theorem boundg29 : Universal (edge g29) 17 :=
  combine_pieces g29 g30 g31 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg30) (by exact @boundg31) (by decide) (by decide)

noncomputable def a7roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g28) :=
  PortOrder.labelled g28 (PortOrder.four 0 2 15 0) (PortOrder.four 0 2 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g1 g18 g29 g1) (PortOrder.four_bounds g1 g18 g29 g1 (by exact @boundg1) (by exact @boundg18) (by exact @boundg29) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g28.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g18 g29 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg28at36 : Universal (edge g28) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g28))).get ([a7] : List (PortOrder.Rule (edge g28))).get 36 18 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g28) 36 :=
  LeafCertificates.relabel g28 g28 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg28at36) (by decide)

def g32 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (13,12), (13,14), (13,15)]

def g33 : Edges 12 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (9,10), (9,11)]

theorem boundg33 : Universal (edge g33) 14 :=
  LeafCertificates.relabel g33 SingleBranchCases.c499c02101933df31 ([0, 9, 10, 11, 2, 1, 3, 4, 6, 5, 7, 8]).get true (by decide) (by decide) (by exact @SingleBranchCases.cb2126c31513eb970) (by decide)

noncomputable def a8roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g32) :=
  PortOrder.labelled g32 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g18 g33 g1) (PortOrder.four_bounds g1 g18 g33 g1 (by exact @boundg1) (by exact @boundg18) (by exact @boundg33) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g32.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g18 g33 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg32at30 : Universal (edge g32) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g32))).get ([a8] : List (PortOrder.Rule (edge g32))).get 30 15 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g32) 30 :=
  LeafCertificates.relabel g32 g32 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg32at30) (by decide)

def g34 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g35 : Edges 13 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (10,8), (10,11), (10,12)]

def g36 : Edges 9 := [(1,0), (1,2), (1,3), (4,5), (6,4), (6,7), (6,8)]

theorem boundg36 : Universal (edge g36) 11 :=
  LeafCertificates.relabel g36 NearLeaf.g131 ([4, 5, 6, 7, 0, 8, 1, 2, 3]).get false (by decide) (by decide) (by exact @NearLeaf.boundg131) (by decide)

theorem boundg35 : Universal (edge g35) 15 :=
  combine_pieces g35 g4 g36 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg4) (by exact @boundg36) (by decide) (by decide)

noncomputable def a9roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g34) :=
  PortOrder.labelled g34 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g18 g35 g1) (PortOrder.four_bounds g1 g18 g35 g1 (by exact @boundg1) (by exact @boundg18) (by exact @boundg35) (by exact @boundg1))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g34.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g18 g35 g1) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg34at32 : Universal (edge g34) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g34))).get ([a9] : List (PortOrder.Rule (edge g34))).get 32 16 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g34) 32 :=
  LeafCertificates.relabel g34 g34 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg34at32) (by decide)

def g37 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g38 : Edges 14 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g39 : Edges 10 := [(1,0), (1,2), (1,3), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg39 : Universal (edge g39) 12 :=
  combine_pieces g39 g26 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg26) (by exact @boundg6) (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 16 :=
  combine_pieces g38 g4 g39 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg4) (by exact @boundg39) (by decide) (by decide)

noncomputable def a10roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g37) :=
  PortOrder.labelled g37 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g18 g38 g1) (PortOrder.four_bounds g1 g18 g38 g1 (by exact @boundg1) (by exact @boundg18) (by exact @boundg38) (by exact @boundg1))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g37.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g18 g38 g1) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg37at34 : Universal (edge g37) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g37))).get ([a10] : List (PortOrder.Rule (edge g37))).get 34 17 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g37) 34 :=
  LeafCertificates.relabel g37 g37 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg37at34) (by decide)

def g40 : Edges 19 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g41 : Edges 15 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (8,10), (8,11), (12,8), (12,13), (12,14)]

theorem boundg41 : Universal (edge g41) 17 :=
  combine_pieces g41 g13 g31 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg13) (by exact @boundg31) (by decide) (by decide)

noncomputable def a11roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g40) :=
  PortOrder.labelled g40 (PortOrder.four 0 2 15 0) (PortOrder.four 0 2 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g1 g18 g41 g1) (PortOrder.four_bounds g1 g18 g41 g1 (by exact @boundg1) (by exact @boundg18) (by exact @boundg41) (by exact @boundg1))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g40.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g18 g41 g1) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg40at36 : Universal (edge g40) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g40))).get ([a11] : List (PortOrder.Rule (edge g40))).get 36 18 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g40) 36 :=
  LeafCertificates.relabel g40 g40 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg40at36) (by decide)

def g42 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (13,12), (14,13), (15,13)]

def g43 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (5,6), (8,7), (9,8), (10,8)]

def g44 : Edges 7 := [(1,0), (1,2), (4,3), (5,4), (6,4)]

theorem boundg44 : Universal (edge g44) 8 :=
  LeafCertificates.relabel g44 PortBatch.g391 ([5, 0, 6, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg391) (by decide)

theorem boundg43 : Universal (edge g43) 12 :=
  combine_pieces g43 g26 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg26) (by exact @boundg44) (by decide) (by decide)

noncomputable def a12roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g42) :=
  PortOrder.labelled g42 (PortOrder.four 0 3 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g1 g2 g43 g1) (PortOrder.four_bounds g1 g2 g43 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg43) (by exact @boundg1))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g42.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g43 g1) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a13roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g42) :=
  PortOrder.labelled g42 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 13 0) (PortOrder.four 14 0 13 0)
    (PortOrder.forests g8 g1 g19 g1) (PortOrder.four_bounds g8 g1 g19 g1 (by exact @boundg8) (by exact @boundg1) (by exact @boundg19) (by exact @boundg1))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g42.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g1 g19 g1) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg42at30 : Universal (edge g42) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g42))).get ([a12, a13] : List (PortOrder.Rule (edge g42))).get 30 15 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g42) 30 :=
  LeafCertificates.relabel g42 g42 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg42at30) (by decide)

def g45 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g46 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (5,6), (7,8), (9,7), (10,9), (11,9)]

def g47 : Edges 8 := [(1,0), (1,2), (3,4), (5,3), (6,5), (7,5)]

def g48 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg48 : Universal (edge g48) 6 :=
  LeafCertificates.relabel g48 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg47 : Universal (edge g47) 9 :=
  combine_pieces g47 g7 g48 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 6 (by exact @boundg7) (by exact @boundg48) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 13 :=
  combine_pieces g46 g26 g47 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg26) (by exact @boundg47) (by decide) (by decide)

noncomputable def a14roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a14 : PortOrder.Rule (edge g45) :=
  PortOrder.labelled g45 (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g1 g2 g46 g1) (PortOrder.four_bounds g1 g2 g46 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg46) (by exact @boundg1))
    a14roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g45.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g46 g1) p)) (a14roles e.1) (a14roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a15roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a15 : PortOrder.Rule (edge g45) :=
  PortOrder.labelled g45 (PortOrder.four 2 0 13 0) (PortOrder.four 2 0 14 0) (PortOrder.four 15 0 14 0)
    (PortOrder.forests g8 g1 g21 g1) (PortOrder.four_bounds g8 g1 g21 g1 (by exact @boundg8) (by exact @boundg1) (by exact @boundg21) (by exact @boundg1))
    a15roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g45.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g1 g21 g1) p)) (a15roles e.1) (a15roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg45at32 : Universal (edge g45) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g45))).get ([a14, a15] : List (PortOrder.Rule (edge g45))).get 32 16 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g45) 32 :=
  LeafCertificates.relabel g45 g45 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg45at32) (by decide)

def g49 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g50 : Edges 13 := [(1,0), (1,2), (1,3), (5,4), (5,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g51 : Edges 9 := [(1,0), (1,2), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg51 : Universal (edge g51) 10 :=
  combine_pieces g51 g27 g7 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg27) (by exact @boundg7) (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 14 :=
  combine_pieces g50 g26 g51 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg26) (by exact @boundg51) (by decide) (by decide)

noncomputable def a16roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a16 : PortOrder.Rule (edge g49) :=
  PortOrder.labelled g49 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests g1 g2 g50 g1) (PortOrder.four_bounds g1 g2 g50 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg50) (by exact @boundg1))
    a16roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g49.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g50 g1) p)) (a16roles e.1) (a16roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a17roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a17 : PortOrder.Rule (edge g49) :=
  PortOrder.labelled g49 (PortOrder.four 2 0 14 0) (PortOrder.four 2 0 16 0) (PortOrder.four 16 0 16 0)
    (PortOrder.forests g8 g1 g24 g1) (PortOrder.four_bounds g8 g1 g24 g1 (by exact @boundg8) (by exact @boundg1) (by exact @boundg24) (by exact @boundg1))
    a17roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g49.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g1 g24 g1) p)) (a17roles e.1) (a17roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg49at34 : Universal (edge g49) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g49))).get ([a16, a17] : List (PortOrder.Rule (edge g49))).get 34 17 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g49) 34 :=
  LeafCertificates.relabel g49 g49 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg49at34) (by decide)

def g52 : Edges 19 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g53 : Edges 14 := [(1,0), (1,2), (1,3), (5,4), (5,6), (7,8), (7,9), (7,10), (11,7), (12,11), (13,11)]

def g54 : Edges 7 := [(1,0), (1,2), (1,3), (5,4), (5,6)]

theorem boundg54 : Universal (edge g54) 8 :=
  LeafCertificates.relabel g54 PortBatch.g655 ([1, 0, 2, 3, 5, 4, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg53 : Universal (edge g53) 15 :=
  combine_pieces g53 g30 g54 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg30) (by exact @boundg54) (by decide) (by decide)

noncomputable def a18roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a18 : PortOrder.Rule (edge g52) :=
  PortOrder.labelled g52 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests g1 g2 g53 g1) (PortOrder.four_bounds g1 g2 g53 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg53) (by exact @boundg1))
    a18roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g52.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g53 g1) p)) (a18roles e.1) (a18roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a19roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a19 : PortOrder.Rule (edge g52) :=
  PortOrder.labelled g52 (PortOrder.four 2 0 15 0) (PortOrder.four 2 0 17 0) (PortOrder.four 17 0 17 0)
    (PortOrder.forests g8 g1 g29 g1) (PortOrder.four_bounds g8 g1 g29 g1 (by exact @boundg8) (by exact @boundg1) (by exact @boundg29) (by exact @boundg1))
    a19roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g52.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g1 g29 g1) p)) (a19roles e.1) (a19roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg52at36 : Universal (edge g52) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g52))).get ([a18, a19] : List (PortOrder.Rule (edge g52))).get 36 18 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g52) 36 :=
  LeafCertificates.relabel g52 g52 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg52at36) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow20
