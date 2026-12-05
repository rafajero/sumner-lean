import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren12
import Sumner_PortCases15
import Sumner_PureSitesLayer05x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow03
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (11,10), (12,1), (13,12), (13,14), (13,15)]

theorem case0 : Universal (edge g0) 30 :=
  LeafCertificates.relabel g0 SingleBranchCases.c293fb8429b6f386a ([6, 1, 0, 13, 14, 15, 9, 10, 11, 12, 7, 8, 2, 3, 4, 5]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.c2fbf222136c4038b) (by decide)

def g1 : Edges 17 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (11,10), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g2 : Edges 0 := []

def g3 : Edges 2 := [(1,0)]

def g4 : Edges 13 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (8,9), (10,8), (10,11), (10,12)]

theorem boundg2 : Universal (edge g2) 0 :=
  LeafCertificates.relabel g2 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg3 : Universal (edge g3) 2 :=
  LeafCertificates.relabel g3 DeferredCases.g3 ([1, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

def g5 : Edges 4 := [(0,1), (0,2), (0,3)]

def g6 : Edges 9 := [(0,1), (0,2), (0,3), (4,5), (6,4), (6,7), (6,8)]

theorem boundg5 : Universal (edge g5) 6 :=
  LeafCertificates.relabel g5 DeferredCases.g6 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg6 : Universal (edge g6) 11 :=
  LeafCertificates.relabel g6 NearLeaf.g131 ([5, 4, 6, 7, 0, 8, 1, 2, 3]).get false (by decide) (by decide) (by exact @NearLeaf.boundg131) (by decide)

theorem boundg4 : Universal (edge g4) 15 :=
  combine_pieces g4 g5 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

noncomputable def a0roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g1) :=
  PortOrder.labelled g1 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g2 g3 g4 g2) (PortOrder.four_bounds g2 g3 g4 g2 (by exact @boundg2) (by exact @boundg3) (by exact @boundg4) (by exact @boundg2))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g3 g4 g2) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg1at32 : Universal (edge g1) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1))).get ([a0] : List (PortOrder.Rule (edge g1))).get 32 16 (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g1) 32 :=
  LeafCertificates.relabel g1 g1 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg1at32) (by decide)

def g7 : Edges 18 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (11,10), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g8 : Edges 14 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g9 : Edges 10 := [(0,1), (0,2), (0,3), (4,5), (4,6), (7,4), (7,8), (7,9)]

def g10 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg10 : Universal (edge g10) 8 :=
  LeafCertificates.relabel g10 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg9 : Universal (edge g9) 12 :=
  combine_pieces g9 g5 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg5) (by exact @boundg10) (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 16 :=
  combine_pieces g8 g5 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg5) (by exact @boundg9) (by decide) (by decide)

noncomputable def a1roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g7) :=
  PortOrder.labelled g7 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g2 g3 g8 g2) (PortOrder.four_bounds g2 g3 g8 g2 (by exact @boundg2) (by exact @boundg3) (by exact @boundg8) (by exact @boundg2))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g3 g8 g2) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg7at34 : Universal (edge g7) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g7))).get ([a1] : List (PortOrder.Rule (edge g7))).get 34 17 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g7) 34 :=
  LeafCertificates.relabel g7 g7 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg7at34) (by decide)

def g11 : Edges 19 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (11,10), (12,1), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g12 : Edges 15 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (12,8), (12,13), (12,14)]

def g13 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

def g14 : Edges 8 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7)]

theorem boundg13 : Universal (edge g13) 10 :=
  LeafCertificates.relabel g13 PendantCases.g648 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg14 : Universal (edge g14) 10 :=
  LeafCertificates.relabel g14 NearLeaf.g11 ([1, 0, 2, 3, 5, 4, 6, 7]).get false (by decide) (by decide) (by exact @NearLeaf.boundg11) (by decide)

theorem boundg12 : Universal (edge g12) 17 :=
  combine_pieces g12 g13 g14 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

noncomputable def a2roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 15 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g11) :=
  PortOrder.labelled g11 (PortOrder.four 0 2 15 0) (PortOrder.four 0 2 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g2 g3 g12 g2) (PortOrder.four_bounds g2 g3 g12 g2 (by exact @boundg2) (by exact @boundg3) (by exact @boundg12) (by exact @boundg2))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g11.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g3 g12 g2) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg11at36 : Universal (edge g11) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g11))).get ([a2] : List (PortOrder.Rule (edge g11))).get 36 18 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g11) 36 :=
  LeafCertificates.relabel g11 g11 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg11at36) (by decide)

def g15 : Edges 16 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (13,12), (14,13), (15,13)]

def g16 : Edges 12 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (9,8), (10,9), (11,9)]

theorem boundg16 : Universal (edge g16) 13 :=
  LeafCertificates.relabel g16 SingleBranchCases.c56badc2c619df6ed ([8, 0, 9, 10, 4, 5, 6, 7, 11, 1, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.cecb7285ce531ad4d) (by decide)

noncomputable def a3roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g15) :=
  PortOrder.labelled g15 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g2 g3 g16 g2) (PortOrder.four_bounds g2 g3 g16 g2 (by exact @boundg2) (by exact @boundg3) (by exact @boundg16) (by exact @boundg2))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g15.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g3 g16 g2) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg15at30 : Universal (edge g15) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g15))).get ([a3] : List (PortOrder.Rule (edge g15))).get 30 15 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g15) 30 :=
  LeafCertificates.relabel g15 g15 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg15at30) (by decide)

def g17 : Edges 17 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g18 : Edges 13 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,9), (10,8), (11,10), (12,10)]

def g19 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (7,6), (8,6)]

theorem boundg19 : Universal (edge g19) 10 :=
  LeafCertificates.relabel g19 PilotChildren.g462 ([3, 4, 5, 6, 0, 7, 1, 2, 8]).get true (by decide) (by decide) (by exact @PilotChildren.boundg462) (by decide)

theorem boundg18 : Universal (edge g18) 14 :=
  combine_pieces g18 g5 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg5) (by exact @boundg19) (by decide) (by decide)

noncomputable def a4roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g17) :=
  PortOrder.labelled g17 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g2 g3 g18 g2) (PortOrder.four_bounds g2 g3 g18 g2 (by exact @boundg2) (by exact @boundg3) (by exact @boundg18) (by exact @boundg2))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g17.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g3 g18 g2) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg17at32 : Universal (edge g17) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g17))).get ([a4] : List (PortOrder.Rule (edge g17))).get 32 16 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g17) 32 :=
  LeafCertificates.relabel g17 g17 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg17at32) (by decide)

def g20 : Edges 18 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g21 : Edges 14 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g22 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g23 : Edges 4 := [(1,0), (2,0), (3,0)]

def g24 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg23 : Universal (edge g23) 6 :=
  LeafCertificates.relabel g23 g5 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg5) (by decide)

theorem boundg24 : Universal (edge g24) 8 :=
  LeafCertificates.relabel g24 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg22 : Universal (edge g22) 12 :=
  combine_pieces g22 g23 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg23) (by exact @boundg24) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 16 :=
  combine_pieces g21 g5 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg5) (by exact @boundg22) (by decide) (by decide)

noncomputable def a5roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g20) :=
  PortOrder.labelled g20 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g2 g3 g21 g2) (PortOrder.four_bounds g2 g3 g21 g2 (by exact @boundg2) (by exact @boundg3) (by exact @boundg21) (by exact @boundg2))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g20.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g3 g21 g2) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg20at34 : Universal (edge g20) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g20))).get ([a5] : List (PortOrder.Rule (edge g20))).get 34 17 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g20) 34 :=
  LeafCertificates.relabel g20 g20 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg20at34) (by decide)

def g25 : Edges 16 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (13,12), (13,14), (13,15)]

theorem case7 : Universal (edge g25) 30 :=
  LeafCertificates.relabel g25 SingleBranchCases.c1544a59d58b56272 ([5, 0, 8, 9, 10, 11, 12, 13, 14, 15, 6, 7, 1, 2, 3, 4]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.cb8207393f57582fd) (by decide)

def g26 : Edges 17 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g27 : Edges 13 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,9), (10,8), (10,11), (10,12)]

def g28 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (6,7), (6,8)]

theorem boundg28 : Universal (edge g28) 11 :=
  LeafCertificates.relabel g28 PureSites.g1363 ([6, 5, 7, 8, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1363) (by decide)

theorem boundg27 : Universal (edge g27) 15 :=
  combine_pieces g27 g5 g28 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg5) (by exact @boundg28) (by decide) (by decide)

noncomputable def a6roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g26) :=
  PortOrder.labelled g26 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g2 g3 g27 g2) (PortOrder.four_bounds g2 g3 g27 g2 (by exact @boundg2) (by exact @boundg3) (by exact @boundg27) (by exact @boundg2))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g26.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g3 g27 g2) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg26at32 : Universal (edge g26) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g26))).get ([a6] : List (PortOrder.Rule (edge g26))).get 32 16 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g26) 32 :=
  LeafCertificates.relabel g26 g26 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg26at32) (by decide)

def g29 : Edges 18 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g30 : Edges 14 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g31 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg31 : Universal (edge g31) 12 :=
  combine_pieces g31 g23 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg23) (by exact @boundg10) (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 16 :=
  combine_pieces g30 g5 g31 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg5) (by exact @boundg31) (by decide) (by decide)

noncomputable def a7roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g29) :=
  PortOrder.labelled g29 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g2 g3 g30 g2) (PortOrder.four_bounds g2 g3 g30 g2 (by exact @boundg2) (by exact @boundg3) (by exact @boundg30) (by exact @boundg2))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g29.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g3 g30 g2) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg29at34 : Universal (edge g29) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g29))).get ([a7] : List (PortOrder.Rule (edge g29))).get 34 17 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g29) 34 :=
  LeafCertificates.relabel g29 g29 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg29at34) (by decide)

def g32 : Edges 16 := [(0,1), (0,10), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (13,12), (14,13), (15,13)]

def roottargetg32at30 : Rooting (rev (edge g32)) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 1, 6, 6, 6, 0, 10, 1, 12, 13, 13]).get,([1, 0, 1, 2, 2, 2, 1, 2, 2, 2, 2, 3, 1, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem targetg32at30 : Universal (edge g32) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g32) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg32at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case10 : Universal (edge g32) 30 :=
  LeafCertificates.relabel g32 g32 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg32at30) (by decide)

def g33 : Edges 17 := [(0,1), (0,10), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (12,13), (14,12), (15,14), (16,14)]

def roottargetg33at32 : Rooting (rev (edge g33)) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 1, 6, 6, 6, 0, 10, 1, 12, 12, 14, 14]).get,([1, 0, 1, 2, 2, 2, 1, 2, 2, 2, 2, 3, 1, 2, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem targetg33at32 : Universal (edge g33) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g33) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg33at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case11 : Universal (edge g33) 32 :=
  LeafCertificates.relabel g33 g33 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg33at32) (by decide)

def g34 : Edges 18 := [(0,1), (0,10), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g35 : Edges 14 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (8,10), (11,8), (12,11), (13,11)]

theorem boundg35 : Universal (edge g35) 16 :=
  combine_pieces g35 g23 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg23) (by exact @boundg22) (by decide) (by decide)

noncomputable def a8roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g34) :=
  PortOrder.labelled g34 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g2 g3 g35 g2) (PortOrder.four_bounds g2 g3 g35 g2 (by exact @boundg2) (by exact @boundg3) (by exact @boundg35) (by exact @boundg2))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g34.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g3 g35 g2) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg34at34 : Universal (edge g34) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g34))).get ([a8] : List (PortOrder.Rule (edge g34))).get 34 17 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g34) 34 :=
  LeafCertificates.relabel g34 g34 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg34at34) (by decide)

def g36 : Edges 16 := [(0,1), (0,10), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (13,12), (13,14), (13,15)]

theorem case13 : Universal (edge g36) 30 :=
  LeafCertificates.relabel g36 SingleBranchCases.c23db4e21bb41200c ([5, 0, 8, 9, 10, 11, 12, 13, 14, 15, 6, 7, 1, 2, 3, 4]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.c7b465f196fd21c98) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow03
