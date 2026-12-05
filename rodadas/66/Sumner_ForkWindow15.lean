import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren19
import Sumner_PilotChildren22
import Sumner_PilotChildren23
import Sumner_PilotChildren24
import Sumner_PortCases01
import Sumner_PortCases04
import Sumner_PortCases10
import Sumner_PortCases15
import Sumner_PortPilotPieces
import Sumner_PureSites02
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer09x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow15
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g1 : Edges 0 := []

def g2 : Edges 4 := [(1,0), (1,2), (3,0)]

def g3 : Edges 12 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 4 :=
  LeafCertificates.relabel g2 PortBatch.g8 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g4 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

def g5 : Edges 5 := [(0,1), (1,2), (3,2), (4,2)]

theorem boundg4 : Universal (edge g4) 10 :=
  LeafCertificates.relabel g4 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg5 : Universal (edge g5) 7 :=
  LeafCertificates.relabel g5 PortPilot.g64 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg3 : Universal (edge g3) 14 :=
  combine_pieces g3 g4 g5 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 7 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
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

def g6 : Edges 19 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g7 : Edges 13 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9), (10,6), (10,11), (10,12)]

def g8 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (5,6), (5,7)]

theorem boundg8 : Universal (edge g8) 12 :=
  LeafCertificates.relabel g8 PendantCases.g56 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PendantCases.boundg56) (by decide)

theorem boundg7 : Universal (edge g7) 15 :=
  combine_pieces g7 g8 g5 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 7 (by exact @boundg8) (by exact @boundg5) (by decide) (by decide)

noncomputable def a1roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g6) :=
  PortOrder.labelled g6 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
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

def g9 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (13,12), (14,13), (15,13)]

def roottargetg9at30 : Rooting (rev (edge g9)) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 0, 6, 7, 8, 7, 0, 11, 12, 13, 13]).get,([0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 3, 1, 2, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg9at30 : Universal (edge g9) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g9) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg9at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case2 : Universal (edge g9) 30 :=
  LeafCertificates.relabel g9 g9 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg9at30) (by decide)

def g10 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (12,13), (14,12), (15,14), (16,14)]

def roottargetg10at32 : Rooting (rev (edge g10)) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 0, 6, 7, 8, 7, 0, 11, 12, 12, 14, 14]).get,([0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 3, 1, 2, 3, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg10at32 : Universal (edge g10) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g10) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg10at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case3 : Universal (edge g10) 32 :=
  LeafCertificates.relabel g10 g10 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg10at32) (by decide)

def g11 : Edges 18 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g12 : Edges 4 := [(1,0), (2,1), (3,0)]

def g13 : Edges 12 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg12 : Universal (edge g12) 4 :=
  LeafCertificates.relabel g12 PortPilot.g29 ([1, 0, 3, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g14 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg14 : Universal (edge g14) 10 :=
  LeafCertificates.relabel g14 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg13 : Universal (edge g13) 14 :=
  combine_pieces g13 g14 g5 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 7 (by exact @boundg14) (by exact @boundg5) (by decide) (by decide)

noncomputable def a2roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g11) :=
  PortOrder.labelled g11 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g12 g13 g1) (PortOrder.four_bounds g1 g12 g13 g1 (by exact @boundg1) (by exact @boundg12) (by exact @boundg13) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g11.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g12 g13 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg11at34 : Universal (edge g11) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g11))).get ([a2] : List (PortOrder.Rule (edge g11))).get 34 17 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g11) 34 :=
  LeafCertificates.relabel g11 g11 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg11at34) (by decide)

def g15 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (13,12), (13,14), (13,15)]

def g16 : Edges 10 := [(0,1), (1,2), (3,2), (4,2), (6,5), (7,6), (7,8), (7,9)]

theorem boundg16 : Universal (edge g16) 12 :=
  LeafCertificates.relabel g16 PortBatch.g575 ([8, 7, 6, 5, 9, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg575) (by decide)

noncomputable def a3roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g15) :=
  PortOrder.labelled g15 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g12 g16 g1) (PortOrder.four_bounds g1 g12 g16 g1 (by exact @boundg1) (by exact @boundg12) (by exact @boundg16) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g15.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g12 g16 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg15at30 : Universal (edge g15) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g15))).get ([a3] : List (PortOrder.Rule (edge g15))).get 30 15 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g15) 30 :=
  LeafCertificates.relabel g15 g15 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg15at30) (by decide)

def g17 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (12,13), (14,12), (14,15), (14,16)]

def g18 : Edges 11 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (8,6), (8,9), (8,10)]

def g19 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg19 : Universal (edge g19) 8 :=
  LeafCertificates.relabel g19 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg18 : Universal (edge g18) 13 :=
  combine_pieces g18 g5 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    7 8 (by exact @boundg5) (by exact @boundg19) (by decide) (by decide)

noncomputable def a4roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g17) :=
  PortOrder.labelled g17 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g12 g18 g1) (PortOrder.four_bounds g1 g12 g18 g1 (by exact @boundg1) (by exact @boundg12) (by exact @boundg18) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g17.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g12 g18 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg17at32 : Universal (edge g17) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g17))).get ([a4] : List (PortOrder.Rule (edge g17))).get 32 16 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g17) 32 :=
  LeafCertificates.relabel g17 g17 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg17at32) (by decide)

def g20 : Edges 18 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

noncomputable def a5roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g20) :=
  PortOrder.labelled g20 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g12 g3 g1) (PortOrder.four_bounds g1 g12 g3 g1 (by exact @boundg1) (by exact @boundg12) (by exact @boundg3) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g20.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g12 g3 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg20at34 : Universal (edge g20) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g20))).get ([a5] : List (PortOrder.Rule (edge g20))).get 34 17 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g20) 34 :=
  LeafCertificates.relabel g20 g20 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg20at34) (by decide)

def g21 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (13,12), (14,13), (15,13)]

def g22 : Edges 15 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (6,9), (8,7), (11,10), (12,11), (13,12), (14,12)]

def g23 : Edges 5 := [(1,0), (1,2), (1,4), (3,2)]

def g24 : Edges 10 := [(0,1), (1,2), (3,2), (4,2), (6,5), (7,6), (8,7), (9,7)]

theorem boundg23 : Universal (edge g23) 8 :=
  LeafCertificates.relabel g23 NearLeaf.g16 ([3, 2, 1, 0, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

theorem boundg24 : Universal (edge g24) 11 :=
  LeafCertificates.relabel g24 PortBatch.g580 ([8, 7, 6, 5, 9, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg580) (by decide)

theorem boundg22 : Universal (edge g22) 16 :=
  combine_pieces g22 g23 g24 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg23) (by exact @boundg24) (by decide) (by decide)

def g21p0 : Rule (edge g21) :=
  labelled_rule g21 g22 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg22) (by exact @boundg1) (by decide) (by decide)

def g25 : Edges 15 := [(1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,9), (8,7), (10,0), (11,10), (12,11), (13,12), (14,12)]

def g26 : Edges 11 := [(1,0), (2,1), (2,3), (2,5), (4,3), (6,0), (7,6), (8,7), (9,8), (10,8)]

def g27 : Edges 4 := [(0,1), (2,1), (3,1)]

def g28 : Edges 10 := [(1,0), (3,2), (5,0), (6,5), (7,6), (8,7), (9,7)]

theorem boundg28 : Universal (edge g28) 10 :=
  LeafCertificates.relabel g28 PureSites.g1623 ([0, 6, 8, 7, 9, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg1623) (by decide)

def g26p2 : Rule (edge g26) :=
  labelled_rule g26 g1 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg28) (by decide) (by decide)

def g29 : Edges 4 := [(0,1), (0,3), (2,1)]

def g30 : Edges 6 := [(1,0), (2,1), (3,2), (4,3), (5,3)]

theorem boundg29 : Universal (edge g29) 4 :=
  LeafCertificates.relabel g29 g2 ([1, 0, 3, 2]).get false (by decide) (by decide) (by exact @boundg2) (by decide)

theorem boundg30 : Universal (edge g30) 7 :=
  LeafCertificates.relabel g30 PortBatch.g584 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

def g26p1 : Rule (edge g26) :=
  labelled_rule g26 g29 g30 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg29) (by exact @boundg30) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 14 :=
  by_window ([g26p2, g26p1] : List (Rule (edge g26))).get 14 0 7 (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 6 :=
  LeafCertificates.relabel g27 DeferredCases.g6 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg25 : Universal (edge g25) 17 :=
  combine_pieces g25 g26 g27 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 6 (by exact @boundg26) (by exact @boundg27) (by decide) (by decide)

def g21p1 : Rule (edge g21) :=
  labelled_rule g21 g1 g25 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg1) (by exact @boundg25) (by decide) (by decide)

def g31 : Edges 11 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8)]

theorem boundg31 : Universal (edge g31) 16 :=
  LeafCertificates.relabel g31 SingleBranchCases.c39efeaa98b4e0e9f ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @SingleBranchCases.c85c747cb9cbae0bb) (by decide)

def g21p6 : Rule (edge g21) :=
  labelled_rule g21 g29 g31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @boundg29) (by exact @boundg31) (by decide) (by decide)

noncomputable def a6roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g21) :=
  PortOrder.labelled g21 (PortOrder.four 4 0 10 0) (PortOrder.four 4 0 11 0) (PortOrder.four 14 0 11 0)
    (PortOrder.forests g29 g1 g24 g1) (PortOrder.four_bounds g29 g1 g24 g1 (by exact @boundg29) (by exact @boundg1) (by exact @boundg24) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g21.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g29 g1 g24 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg21at30 : Universal (edge g21) 30 :=
  PortOrder.by_crossing ([g21p0, g21p1, g21p6] : List (Rule (edge g21))).get ([a6] : List (PortOrder.Rule (edge g21))).get 30 15 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g21) 30 :=
  LeafCertificates.relabel g21 g21 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg21at30) (by decide)

def g32 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (12,13), (14,12), (15,14), (16,14)]

def g33 : Edges 16 := [(1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,9), (8,7), (10,0), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g34 : Edges 12 := [(1,0), (2,1), (2,3), (2,5), (4,3), (6,0), (7,6), (7,8), (9,7), (10,9), (11,9)]

def g35 : Edges 11 := [(1,0), (3,2), (5,0), (6,5), (6,7), (8,6), (9,8), (10,8)]

def g36 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (5,3), (6,5), (7,5)]

def g37 : Edges 3 := [(1,0)]

def g38 : Edges 2 := []

def g39 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg38 : Universal (edge g38) 2 :=
  LeafCertificates.relabel g38 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg39 : Universal (edge g39) 5 :=
  LeafCertificates.relabel g39 PilotChildren.g854 ([3, 4, 0, 1, 2]).get false (by decide) (by decide) (by exact @PilotChildren.boundg854) (by decide)

def g36p5 : Rule (edge g36) :=
  labelled_rule g36 g38 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg38) (by exact @boundg39) (by decide) (by decide)

def g40 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,4), (6,4)]

def g41 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg41 : Universal (edge g41) 4 :=
  LeafCertificates.relabel g41 g12 ([2, 1, 0, 3]).get true (by decide) (by decide) (by exact @boundg12) (by decide)

def g40p4 : Rule (edge g40) :=
  labelled_rule g40 g38 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg38) (by exact @boundg41) (by decide) (by decide)

def g42 : Edges 6 := [(1,0), (2,1), (2,3), (4,2), (5,4)]

theorem boundg42 : Universal (edge g42) 6 :=
  LeafCertificates.relabel g42 PilotChildren.g727 ([4, 0, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PilotChildren.boundg727) (by decide)

def g40p5 : Rule (edge g40) :=
  labelled_rule g40 g1 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg42) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 8 :=
  by_window ([g40p4, g40p5] : List (Rule (edge g40))).get 8 0 4 (by decide) (by decide)

def g36p1 : Rule (edge g36) :=
  labelled_rule g36 g1 g40 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg40) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 10 :=
  by_window ([g36p5, g36p1] : List (Rule (edge g36))).get 10 0 5 (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 3 :=
  LeafCertificates.relabel g37 DeferredCases.g82 ([0, 2, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg82) (by decide)

theorem boundg35 : Universal (edge g35) 11 :=
  combine_pieces g35 g36 g37 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg36) (by exact @boundg37) (by decide) (by decide)

def g34p2 : Rule (edge g34) :=
  labelled_rule g34 g1 g35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg1) (by exact @boundg35) (by decide) (by decide)

def g34p1 : Rule (edge g34) :=
  labelled_rule g34 g29 g40 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @boundg29) (by exact @boundg40) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 16 :=
  by_window ([g34p2, g34p1] : List (Rule (edge g34))).get 16 0 8 (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 18 :=
  combine_pieces g33 g34 g27 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @boundg34) (by exact @boundg27) (by decide) (by decide)

def g32p1 : Rule (edge g32) :=
  labelled_rule g32 g1 g33 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg33) (by decide) (by decide)

def g43 : Edges 12 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (9,7), (10,9), (11,9)]

def g44 : Edges 11 := [(1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,6), (9,8), (10,8)]

theorem boundg44 : Universal (edge g44) 12 :=
  combine_pieces g44 g27 g40 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg27) (by exact @boundg40) (by decide) (by decide)

def g43p1 : Rule (edge g43) :=
  labelled_rule g43 g1 g44 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg1) (by exact @boundg44) (by decide) (by decide)

def g45 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

def g46 : Edges 6 := [(1,0), (1,2), (2,3), (4,3), (5,3)]

theorem boundg45 : Universal (edge g45) 6 :=
  LeafCertificates.relabel g45 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg46 : Universal (edge g46) 8 :=
  LeafCertificates.relabel g46 PilotChildren.g862 ([5, 4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

def g43p6 : Rule (edge g43) :=
  labelled_rule g43 g45 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 8 (by exact @boundg45) (by exact @boundg46) (by decide) (by decide)

def g47 : Edges 3 := [(1,0), (2,0)]

def g48 : Edges 8 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0)]

theorem boundg47 : Universal (edge g47) 4 :=
  LeafCertificates.relabel g47 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg48 : Universal (edge g48) 10 :=
  LeafCertificates.relabel g48 PureSites.g136 ([0, 3, 4, 5, 6, 7, 1, 2]).get false (by decide) (by decide) (by exact @PureSites.boundg136) (by decide)

def g43p7 : Rule (edge g43) :=
  labelled_rule g43 g47 g48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg47) (by exact @boundg48) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 16 :=
  by_window ([g43p1, g43p6, g43p7] : List (Rule (edge g43))).get 16 0 8 (by decide) (by decide)

def g32p6 : Rule (edge g32) :=
  labelled_rule g32 g29 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 16 (by exact @boundg29) (by exact @boundg43) (by decide) (by decide)

theorem targetg32at32 : Universal (edge g32) 32 :=
  by_window ([g32p1, g32p6] : List (Rule (edge g32))).get 32 0 16 (by decide) (by decide)

theorem case9 : Universal (edge g32) 32 :=
  LeafCertificates.relabel g32 g32 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg32at32) (by decide)

def g49 : Edges 18 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g50 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

def g51 : Edges 11 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (7,10), (9,8)]

theorem boundg50 : Universal (edge g50) 8 :=
  LeafCertificates.relabel g50 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg51 : Universal (edge g51) 16 :=
  LeafCertificates.relabel g51 SingleBranchCases.cafe2efcef4547cd6 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @SingleBranchCases.c4782502162e74c29) (by decide)

def g49p11 : Rule (edge g49) :=
  labelled_rule g49 g50 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 16 (by exact @boundg50) (by exact @boundg51) (by decide) (by decide)

def g52 : Edges 12 := [(1,0), (1,2), (1,4), (3,2), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg52 : Universal (edge g52) 15 :=
  combine_pieces g52 g23 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg23) (by exact @boundg14) (by decide) (by decide)

noncomputable def a7roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g49) :=
  PortOrder.labelled g49 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests g1 g27 g52 g1) (PortOrder.four_bounds g1 g27 g52 g1 (by exact @boundg1) (by exact @boundg27) (by exact @boundg52) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g49.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g27 g52 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg49at34 : Universal (edge g49) 34 :=
  PortOrder.by_crossing ([g49p11] : List (Rule (edge g49))).get ([a7] : List (PortOrder.Rule (edge g49))).get 34 17 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g49) 34 :=
  LeafCertificates.relabel g49 g49 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg49at34) (by decide)

def g53 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (13,12), (13,14), (13,15)]

def g54 : Edges 15 := [(1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,9), (8,7), (10,0), (11,10), (12,11), (12,13), (12,14)]

def g55 : Edges 11 := [(1,0), (2,1), (2,3), (2,5), (4,3), (6,0), (7,6), (8,7), (8,9), (8,10)]

def g56 : Edges 10 := [(1,0), (3,2), (5,0), (6,5), (7,6), (7,8), (7,9)]

def g57 : Edges 7 := [(1,0), (2,0), (3,2), (4,3), (4,5), (4,6)]

theorem boundg57 : Universal (edge g57) 10 :=
  LeafCertificates.relabel g57 PureSites.g1337 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1337) (by decide)

theorem boundg56 : Universal (edge g56) 10 :=
  combine_pieces g56 g57 g37 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @boundg57) (by exact @boundg37) (by decide) (by decide)

def g55p2 : Rule (edge g55) :=
  labelled_rule g55 g1 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg56) (by decide) (by decide)

def g58 : Edges 6 := [(1,0), (2,1), (3,2), (3,4), (3,5)]

theorem boundg58 : Universal (edge g58) 8 :=
  LeafCertificates.relabel g58 PilotChildren.g906 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg906) (by decide)

def g55p1 : Rule (edge g55) :=
  labelled_rule g55 g29 g58 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @boundg29) (by exact @boundg58) (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 16 :=
  by_window ([g55p2, g55p1] : List (Rule (edge g55))).get 16 0 8 (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 17 :=
  combine_pieces g54 g55 g27 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @boundg55) (by exact @boundg27) (by decide) (by decide)

def g53p1 : Rule (edge g53) :=
  labelled_rule g53 g1 g54 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg1) (by exact @boundg54) (by decide) (by decide)

def g59 : Edges 11 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (8,9), (8,10)]

def g60 : Edges 10 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6)]

def g61 : Edges 8 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6)]

def g62 : Edges 7 := [(1,2), (3,2), (4,2), (5,0), (6,5)]

theorem boundg62 : Universal (edge g62) 7 :=
  LeafCertificates.relabel g62 NearLeaf.g26 ([1, 3, 2, 4, 5, 0, 6]).get true (by decide) (by decide) (by exact @NearLeaf.boundg26) (by decide)

def g61p1 : Rule (edge g61) :=
  labelled_rule g61 g1 g62 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg62) (by decide) (by decide)

def g63 : Edges 4 := [(1,0), (2,0), (3,2)]

theorem boundg63 : Universal (edge g63) 4 :=
  LeafCertificates.relabel g63 g41 ([2, 3, 1, 0]).get true (by decide) (by decide) (by exact @boundg41) (by decide)

def g61p2 : Rule (edge g61) :=
  labelled_rule g61 g63 g47 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 4 (by exact @boundg63) (by exact @boundg47) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 11 :=
  by_window ([g61p1, g61p2] : List (Rule (edge g61))).get 11 0 4 (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 11 :=
  combine_pieces g60 g61 g38 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg61) (by exact @boundg38) (by decide) (by decide)

def g59p8 : Rule (edge g59) :=
  labelled_rule g59 g1 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg1) (by exact @boundg60) (by decide) (by decide)

def g64 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg64 : Universal (edge g64) 6 :=
  LeafCertificates.relabel g64 g27 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg27) (by decide)

def g59p6 : Rule (edge g59) :=
  labelled_rule g59 g64 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @boundg64) (by exact @boundg46) (by decide) (by decide)

def g65 : Edges 3 := [(0,1), (0,2)]

def g66 : Edges 7 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0)]

theorem boundg65 : Universal (edge g65) 4 :=
  LeafCertificates.relabel g65 g47 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg47) (by decide)

theorem boundg66 : Universal (edge g66) 10 :=
  LeafCertificates.relabel g66 PureSites.g137 ([0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @PureSites.boundg137) (by decide)

def g59p7 : Rule (edge g59) :=
  labelled_rule g59 g65 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg65) (by exact @boundg66) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 16 :=
  by_window ([g59p8, g59p6, g59p7] : List (Rule (edge g59))).get 16 0 8 (by decide) (by decide)

def g53p6 : Rule (edge g53) :=
  labelled_rule g53 g29 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @boundg29) (by exact @boundg59) (by decide) (by decide)

noncomputable def a8roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g53) :=
  PortOrder.labelled g53 (PortOrder.four 4 0 10 0) (PortOrder.four 4 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g29 g1 g16 g1) (PortOrder.four_bounds g29 g1 g16 g1 (by exact @boundg29) (by exact @boundg1) (by exact @boundg16) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g53.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g29 g1 g16 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg53at30 : Universal (edge g53) 30 :=
  PortOrder.by_crossing ([g53p1, g53p6] : List (Rule (edge g53))).get ([a8] : List (PortOrder.Rule (edge g53))).get 30 15 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g53) 30 :=
  LeafCertificates.relabel g53 g53 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg53at30) (by decide)

def g67 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (12,13), (14,12), (14,15), (14,16)]

def g68 : Edges 16 := [(1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,9), (8,7), (10,0), (11,10), (11,12), (13,11), (13,14), (13,15)]

def g69 : Edges 12 := [(1,0), (2,1), (2,3), (2,5), (4,3), (6,0), (7,6), (7,8), (9,7), (9,10), (9,11)]

def g70 : Edges 11 := [(1,0), (3,2), (5,0), (6,5), (6,7), (8,6), (8,9), (8,10)]

def g71 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (5,3), (5,6), (5,7)]

def g72 : Edges 7 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg72 : Universal (edge g72) 7 :=
  LeafCertificates.relabel g72 SingleBranchCases.c2f47caf7cc521968 ([0, 1, 4, 5, 6, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.c7510264fea5dbd70) (by decide)

def g71p5 : Rule (edge g71) :=
  labelled_rule g71 g1 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg72) (by decide) (by decide)

def g73 : Edges 4 := [(1,0), (2,0)]

theorem boundg73 : Universal (edge g73) 4 :=
  LeafCertificates.relabel g73 DeferredCases.g56 ([1, 2, 3, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg56) (by decide)

def g71p3 : Rule (edge g71) :=
  labelled_rule g71 g65 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg65) (by exact @boundg73) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 11 :=
  by_window ([g71p5, g71p3] : List (Rule (edge g71))).get 11 0 4 (by decide) (by decide)

theorem boundg70 : Universal (edge g70) 11 :=
  combine_pieces g70 g71 g37 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg71) (by exact @boundg37) (by decide) (by decide)

def g69p2 : Rule (edge g69) :=
  labelled_rule g69 g1 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg1) (by exact @boundg70) (by decide) (by decide)

def g74 : Edges 8 := [(1,0), (2,1), (2,3), (2,5), (4,3), (6,0)]

theorem boundg74 : Universal (edge g74) 8 :=
  LeafCertificates.relabel g74 SingleBranchCases.cbd55ef5634f78c8d ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @SingleBranchCases.c23b8c1b1f88d9080) (by decide)

def g69p7 : Rule (edge g69) :=
  labelled_rule g69 g65 g74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg65) (by exact @boundg74) (by decide) (by decide)

theorem boundg69 : Universal (edge g69) 16 :=
  by_window ([g69p2, g69p7] : List (Rule (edge g69))).get 16 0 8 (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 18 :=
  combine_pieces g68 g69 g27 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @boundg69) (by exact @boundg27) (by decide) (by decide)

def g67p1 : Rule (edge g67) :=
  labelled_rule g67 g1 g68 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg68) (by decide) (by decide)

def g75 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg75 : Universal (edge g75) 7 :=
  LeafCertificates.relabel g75 g5 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg5) (by decide)

def g67p11 : Rule (edge g67) :=
  labelled_rule g67 g75 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 16 (by exact @boundg75) (by exact @boundg51) (by decide) (by decide)

theorem targetg67at32 : Universal (edge g67) 32 :=
  by_window ([g67p1, g67p11] : List (Rule (edge g67))).get 32 0 16 (by decide) (by decide)

theorem case12 : Universal (edge g67) 32 :=
  LeafCertificates.relabel g67 g67 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg67at32) (by decide)

def g76 : Edges 18 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g77 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg77 : Universal (edge g77) 8 :=
  LeafCertificates.relabel g77 g19 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg19) (by decide)

def g76p11 : Rule (edge g76) :=
  labelled_rule g76 g77 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 16 (by exact @boundg77) (by exact @boundg51) (by decide) (by decide)

def g78 : Edges 12 := [(1,0), (1,2), (1,4), (3,2), (6,5), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg78 : Universal (edge g78) 15 :=
  combine_pieces g78 g23 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg23) (by exact @boundg4) (by decide) (by decide)

noncomputable def a9roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g76) :=
  PortOrder.labelled g76 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests g1 g27 g78 g1) (PortOrder.four_bounds g1 g27 g78 g1 (by exact @boundg1) (by exact @boundg27) (by exact @boundg78) (by exact @boundg1))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g76.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g27 g78 g1) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg76at34 : Universal (edge g76) 34 :=
  PortOrder.by_crossing ([g76p11] : List (Rule (edge g76))).get ([a9] : List (PortOrder.Rule (edge g76))).get 34 17 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g76) 34 :=
  LeafCertificates.relabel g76 g76 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg76at34) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow15
