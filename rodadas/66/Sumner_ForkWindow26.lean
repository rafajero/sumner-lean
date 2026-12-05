import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren19
import Sumner_PilotChildren21
import Sumner_PilotChildren22
import Sumner_PilotChildren24
import Sumner_PortCases01
import Sumner_PortCases09
import Sumner_PortCases10
import Sumner_PortCases15
import Sumner_PortPilotPieces
import Sumner_PureSitesLayer07x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow26
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(0,1), (0,8), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g1 : Edges 0 := []

def g2 : Edges 4 := [(1,0), (1,2), (3,2)]

def g3 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 4 :=
  LeafCertificates.relabel g2 PortBatch.g8 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g4 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

def g5 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg4 : Universal (edge g4) 8 :=
  LeafCertificates.relabel g4 NearLeaf.g16 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

theorem boundg5 : Universal (edge g5) 10 :=
  LeafCertificates.relabel g5 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg3 : Universal (edge g3) 15 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 16 15 0)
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

def g6 : Edges 19 := [(0,1), (0,8), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g7 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (6,9), (10,6), (10,11), (10,12)]

def g8 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (5,6), (5,7)]

theorem boundg8 : Universal (edge g8) 12 :=
  LeafCertificates.relabel g8 PendantCases.g56 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PendantCases.boundg56) (by decide)

theorem boundg7 : Universal (edge g7) 16 :=
  combine_pieces g7 g8 g4 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg8) (by exact @boundg4) (by decide) (by decide)

noncomputable def a1roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g6) :=
  PortOrder.labelled g6 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 17 16 0)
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

def g9 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10), (12,7), (13,12), (14,13), (15,13)]

def roottargetg9at30 : Rooting (rev (edge g9)) :=
  ⟨1,([1, 1, 1, 2, 3, 4, 4, 1, 0, 8, 9, 10, 7, 12, 13, 13]).get,([1, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 5, 2, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg9at30 : Universal (edge g9) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g9) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg9at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case2 : Universal (edge g9) 30 :=
  LeafCertificates.relabel g9 g9 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg9at30) (by decide)

def g10 : Edges 17 := [(0,1), (0,8), (2,1), (3,2), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (14,12), (15,14), (16,14)]

def roottargetg10at32 : Rooting (rev (edge g10)) :=
  ⟨1,([1, 1, 1, 2, 3, 4, 4, 1, 0, 8, 9, 10, 7, 12, 12, 14, 14]).get,([1, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 5, 2, 3, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg10at32 : Universal (edge g10) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g10) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg10at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case3 : Universal (edge g10) 32 :=
  LeafCertificates.relabel g10 g10 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg10at32) (by decide)

def g11 : Edges 18 := [(0,1), (0,8), (2,1), (3,2), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g12 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g13 : Edges 5 := [(1,0), (1,2), (3,2), (4,2)]

def g14 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg13 : Universal (edge g13) 8 :=
  LeafCertificates.relabel g13 g4 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg4) (by decide)

theorem boundg14 : Universal (edge g14) 10 :=
  LeafCertificates.relabel g14 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg12 : Universal (edge g12) 15 :=
  combine_pieces g12 g13 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

noncomputable def a2roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g11) :=
  PortOrder.labelled g11 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests g1 g2 g12 g1) (PortOrder.four_bounds g1 g2 g12 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg12) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g11.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g12 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg11at34 : Universal (edge g11) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g11))).get ([a2] : List (PortOrder.Rule (edge g11))).get 34 17 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g11) 34 :=
  LeafCertificates.relabel g11 g11 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg11at34) (by decide)

def g15 : Edges 19 := [(0,1), (0,8), (2,1), (3,2), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g16 : Edges 13 := [(1,0), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9), (10,6), (11,10), (12,10)]

def g17 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (6,5), (7,5)]

theorem boundg17 : Universal (edge g17) 12 :=
  LeafCertificates.relabel g17 PortBatch.g837 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg837) (by decide)

theorem boundg16 : Universal (edge g16) 16 :=
  combine_pieces g16 g17 g13 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg17) (by exact @boundg13) (by decide) (by decide)

noncomputable def a3roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g15) :=
  PortOrder.labelled g15 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests g1 g2 g16 g1) (PortOrder.four_bounds g1 g2 g16 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg16) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g15.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g16 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg15at36 : Universal (edge g15) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g15))).get ([a3] : List (PortOrder.Rule (edge g15))).get 36 18 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g15) 36 :=
  LeafCertificates.relabel g15 g15 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg15at36) (by decide)

def g18 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10), (12,7), (13,12), (13,14), (13,15)]

def g19 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (6,5), (7,6), (7,8), (7,9)]

theorem boundg19 : Universal (edge g19) 12 :=
  LeafCertificates.relabel g19 PortBatch.g572 ([8, 7, 6, 5, 9, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg572) (by decide)

noncomputable def a4roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g18) :=
  PortOrder.labelled g18 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g2 g19 g1) (PortOrder.four_bounds g1 g2 g19 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg19) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g18.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g19 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg18at30 : Universal (edge g18) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g18))).get ([a4] : List (PortOrder.Rule (edge g18))).get 30 15 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g18) 30 :=
  LeafCertificates.relabel g18 g18 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg18at30) (by decide)

def g20 : Edges 17 := [(0,1), (0,8), (2,1), (3,2), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (14,12), (14,15), (14,16)]

def g21 : Edges 11 := [(1,0), (1,2), (3,2), (4,2), (6,5), (6,7), (8,6), (8,9), (8,10)]

def g22 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg22 : Universal (edge g22) 8 :=
  LeafCertificates.relabel g22 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg21 : Universal (edge g21) 13 :=
  combine_pieces g21 g13 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg13) (by exact @boundg22) (by decide) (by decide)

noncomputable def a5roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g20) :=
  PortOrder.labelled g20 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g2 g21 g1) (PortOrder.four_bounds g1 g2 g21 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg21) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g20.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g21 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg20at32 : Universal (edge g20) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g20))).get ([a5] : List (PortOrder.Rule (edge g20))).get 32 16 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g20) 32 :=
  LeafCertificates.relabel g20 g20 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg20at32) (by decide)

def g23 : Edges 18 := [(0,1), (0,8), (2,1), (3,2), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g24 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg24 : Universal (edge g24) 15 :=
  combine_pieces g24 g13 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg13) (by exact @boundg5) (by decide) (by decide)

noncomputable def a6roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g23) :=
  PortOrder.labelled g23 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests g1 g2 g24 g1) (PortOrder.four_bounds g1 g2 g24 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg24) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g23.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g24 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg23at34 : Universal (edge g23) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g23))).get ([a6] : List (PortOrder.Rule (edge g23))).get 34 17 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g23) 34 :=
  LeafCertificates.relabel g23 g23 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg23at34) (by decide)

def g25 : Edges 19 := [(0,1), (0,8), (2,1), (3,2), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g26 : Edges 13 := [(1,0), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9), (10,6), (10,11), (10,12)]

theorem boundg26 : Universal (edge g26) 16 :=
  combine_pieces g26 g8 g13 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg8) (by exact @boundg13) (by decide) (by decide)

noncomputable def a7roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g25) :=
  PortOrder.labelled g25 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests g1 g2 g26 g1) (PortOrder.four_bounds g1 g2 g26 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg26) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g25.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g26 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg25at36 : Universal (edge g25) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g25))).get ([a7] : List (PortOrder.Rule (edge g25))).get 36 18 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g25) 36 :=
  LeafCertificates.relabel g25 g25 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg25at36) (by decide)

def g27 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (13,12), (14,13), (15,13)]

def g28 : Edges 15 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (8,7), (8,9), (10,9), (11,6), (12,11), (13,12), (14,12)]

def g29 : Edges 11 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8)]

def g30 : Edges 10 := [(1,0), (2,1), (5,0), (6,5), (7,6), (8,7), (9,7)]

def g31 : Edges 8 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,5), (7,5)]

def g32 : Edges 2 := []

def g33 : Edges 5 := [(1,0), (2,1), (3,0), (4,3)]

theorem boundg32 : Universal (edge g32) 2 :=
  LeafCertificates.relabel g32 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg33 : Universal (edge g33) 5 :=
  LeafCertificates.relabel g33 PortPilot.g27 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg27) (by decide)

def g31p5 : Rule (edge g31) :=
  labelled_rule g31 g32 g33 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg32) (by exact @boundg33) (by decide) (by decide)

def g34 : Edges 7 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,5)]

theorem boundg34 : Universal (edge g34) 7 :=
  LeafCertificates.relabel g34 SingleBranchCases.c9d600f894d57c86a ([0, 5, 6, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @SingleBranchCases.c33bb640c5a97a604) (by decide)

def g31p6 : Rule (edge g31) :=
  labelled_rule g31 g1 g34 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg34) (by decide) (by decide)

def g35 : Edges 3 := [(1,0), (2,0)]

def g36 : Edges 4 := [(1,0), (2,1), (3,0)]

theorem boundg35 : Universal (edge g35) 4 :=
  LeafCertificates.relabel g35 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg36 : Universal (edge g36) 4 :=
  LeafCertificates.relabel g36 PortPilot.g29 ([1, 0, 3, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g31p4 : Rule (edge g31) :=
  labelled_rule g31 g35 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg35) (by exact @boundg36) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 9 :=
  by_window ([g31p5, g31p6, g31p4] : List (Rule (edge g31))).get 9 0 4 (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 10 :=
  combine_pieces g30 g31 g32 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 2 (by exact @boundg31) (by exact @boundg32) (by decide) (by decide)

def g29p3 : Rule (edge g29) :=
  labelled_rule g29 g1 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg30) (by decide) (by decide)

def g37 : Edges 4 := [(1,0), (1,2), (1,3)]

def g38 : Edges 6 := [(1,0), (2,1), (3,2), (4,3), (5,3)]

theorem boundg37 : Universal (edge g37) 6 :=
  LeafCertificates.relabel g37 DeferredCases.g6 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg38 : Universal (edge g38) 7 :=
  LeafCertificates.relabel g38 PortBatch.g584 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

def g29p1 : Rule (edge g29) :=
  labelled_rule g29 g37 g38 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 7 (by exact @boundg37) (by exact @boundg38) (by decide) (by decide)

def g39 : Edges 3 := [(0,1), (0,2)]

def g40 : Edges 7 := [(1,0), (2,0), (3,2), (4,3), (5,4), (6,4)]

theorem boundg39 : Universal (edge g39) 4 :=
  LeafCertificates.relabel g39 g35 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg35) (by decide)

theorem boundg40 : Universal (edge g40) 9 :=
  LeafCertificates.relabel g40 PureSites.g1385 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1385) (by decide)

def g29p2 : Rule (edge g29) :=
  labelled_rule g29 g39 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 9 (by exact @boundg39) (by exact @boundg40) (by decide) (by decide)

def g41 : Edges 4 := [(1,0), (2,1), (3,1)]

def g42 : Edges 6 := [(1,0), (2,1), (3,2), (3,4), (3,5)]

theorem boundg41 : Universal (edge g41) 5 :=
  LeafCertificates.relabel g41 NearLeaf.g142 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem boundg42 : Universal (edge g42) 8 :=
  LeafCertificates.relabel g42 PilotChildren.g906 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg906) (by decide)

def g29p6 : Rule (edge g29) :=
  labelled_rule g29 g41 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 8 (by exact @boundg41) (by exact @boundg42) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 14 :=
  by_window ([g29p3, g29p1, g29p2, g29p6] : List (Rule (edge g29))).get 14 0 7 (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 15 :=
  combine_pieces g28 g29 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 4 (by exact @boundg29) (by exact @boundg2) (by decide) (by decide)

def g27p0 : Rule (edge g27) :=
  labelled_rule g27 g1 g28 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 15 (by exact @boundg1) (by exact @boundg28) (by decide) (by decide)

theorem targetg27at30 : Universal (edge g27) 30 := by
  intro V _ R law room; exact single g27p0 R law (by change 30≤_; omega)

theorem case10 : Universal (edge g27) 30 :=
  LeafCertificates.relabel g27 g27 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg27at30) (by decide)

def g43 : Edges 17 := [(0,1), (0,8), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (14,12), (15,14), (16,14)]

def g44 : Edges 16 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (8,7), (8,9), (10,9), (11,6), (11,12), (13,11), (14,13), (15,13)]

def g45 : Edges 12 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (9,7), (10,9), (11,9)]

def g46 : Edges 11 := [(1,0), (2,1), (5,0), (6,5), (6,7), (8,6), (9,8), (10,8)]

def g47 : Edges 9 := [(1,0), (2,1), (3,0), (4,3), (4,5), (6,4), (7,6), (8,6)]

def g48 : Edges 6 := [(1,0), (2,1), (3,0), (4,3), (4,5)]

theorem boundg48 : Universal (edge g48) 6 :=
  LeafCertificates.relabel g48 PilotChildren.g793 ([1, 0, 4, 2, 3, 5]).get false (by decide) (by decide) (by exact @PilotChildren.boundg793) (by decide)

def g47p6 : Rule (edge g47) :=
  labelled_rule g47 g32 g48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 6 (by exact @boundg32) (by exact @boundg48) (by decide) (by decide)

def g49 : Edges 1 := []

def g50 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,4), (6,4)]

theorem boundg49 : Universal (edge g49) 1 :=
  LeafCertificates.relabel g49 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

def g51 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg51 : Universal (edge g51) 4 :=
  LeafCertificates.relabel g51 g36 ([2, 1, 0, 3]).get true (by decide) (by decide) (by exact @boundg36) (by decide)

def g50p4 : Rule (edge g50) :=
  labelled_rule g50 g32 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg32) (by exact @boundg51) (by decide) (by decide)

def g52 : Edges 6 := [(1,0), (2,1), (2,3), (4,2), (5,4)]

theorem boundg52 : Universal (edge g52) 6 :=
  LeafCertificates.relabel g52 PilotChildren.g727 ([4, 0, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PilotChildren.boundg727) (by decide)

def g50p5 : Rule (edge g50) :=
  labelled_rule g50 g1 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg52) (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 8 :=
  by_window ([g50p4, g50p5] : List (Rule (edge g50))).get 8 0 4 (by decide) (by decide)

def g47p1 : Rule (edge g47) :=
  labelled_rule g47 g49 g50 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 8 (by exact @boundg49) (by exact @boundg50) (by decide) (by decide)

def g53 : Edges 5 := [(1,0), (2,1), (3,0)]

theorem boundg53 : Universal (edge g53) 5 :=
  LeafCertificates.relabel g53 PortBatch.g518 ([1, 0, 3, 2, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg518) (by decide)

def g47p4 : Rule (edge g47) :=
  labelled_rule g47 g35 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg35) (by exact @boundg53) (by decide) (by decide)

def g54 : Edges 8 := [(1,0), (2,1), (3,0), (4,3), (4,5), (6,4), (7,6)]

def g55 : Edges 4 := [(0,1), (2,0), (3,2)]

def g56 : Edges 3 := [(1,0), (2,1)]

theorem boundg55 : Universal (edge g55) 4 :=
  LeafCertificates.relabel g55 PortPilot.g12 ([1, 2, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

theorem boundg56 : Universal (edge g56) 3 :=
  LeafCertificates.relabel g56 NearLeaf.g28 ([2, 0, 1]).get false (by decide) (by decide) (by exact @NearLeaf.boundg28) (by decide)

def g54p3 : Rule (edge g54) :=
  labelled_rule g54 g55 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg55) (by exact @boundg56) (by decide) (by decide)

def g57 : Edges 2 := [(1,0)]

theorem boundg57 : Universal (edge g57) 2 :=
  LeafCertificates.relabel g57 DeferredCases.g3 ([1, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

def g54p4 : Rule (edge g54) :=
  labelled_rule g54 g57 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg57) (by exact @boundg53) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 9 :=
  by_window ([g54p3, g54p4] : List (Rule (edge g54))).get 9 2 3 (by decide) (by decide)

def g47p7 : Rule (edge g47) :=
  labelled_rule g47 g1 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 9 (by exact @boundg1) (by exact @boundg54) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 10 :=
  by_window ([g47p6, g47p1, g47p4, g47p7] : List (Rule (edge g47))).get 10 0 5 (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 11 :=
  combine_pieces g46 g47 g32 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 2 (by exact @boundg47) (by exact @boundg32) (by decide) (by decide)

def g45p3 : Rule (edge g45) :=
  labelled_rule g45 g1 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg1) (by exact @boundg46) (by decide) (by decide)

def g45p1 : Rule (edge g45) :=
  labelled_rule g45 g37 g50 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 8 (by exact @boundg37) (by exact @boundg50) (by decide) (by decide)

def g58 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (5,3), (6,5), (7,5)]

def g59 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg59 : Universal (edge g59) 5 :=
  LeafCertificates.relabel g59 PilotChildren.g854 ([3, 4, 0, 1, 2]).get false (by decide) (by decide) (by exact @PilotChildren.boundg854) (by decide)

def g58p5 : Rule (edge g58) :=
  labelled_rule g58 g32 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg32) (by exact @boundg59) (by decide) (by decide)

def g58p1 : Rule (edge g58) :=
  labelled_rule g58 g1 g50 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg50) (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 10 :=
  by_window ([g58p5, g58p1] : List (Rule (edge g58))).get 10 0 5 (by decide) (by decide)

def g45p2 : Rule (edge g45) :=
  labelled_rule g45 g39 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @boundg39) (by exact @boundg58) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 16 :=
  by_window ([g45p3, g45p1, g45p2] : List (Rule (edge g45))).get 16 0 8 (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 16 :=
  combine_pieces g44 g45 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @boundg45) (by exact @boundg2) (by decide) (by decide)

def g43p0 : Rule (edge g43) :=
  labelled_rule g43 g1 g44 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @boundg1) (by exact @boundg44) (by decide) (by decide)

theorem targetg43at32 : Universal (edge g43) 32 := by
  intro V _ R law room; exact single g43p0 R law (by change 32≤_; omega)

theorem case11 : Universal (edge g43) 32 :=
  LeafCertificates.relabel g43 g43 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg43at32) (by decide)

def g60 : Edges 18 := [(0,1), (0,8), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g61 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g62 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg62 : Universal (edge g62) 7 :=
  LeafCertificates.relabel g62 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg61 : Universal (edge g61) 14 :=
  combine_pieces g61 g14 g62 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 7 (by exact @boundg14) (by exact @boundg62) (by decide) (by decide)

noncomputable def a8roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g60) :=
  PortOrder.labelled g60 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g2 g61 g1) (PortOrder.four_bounds g1 g2 g61 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg61) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g60.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g61 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg60at34 : Universal (edge g60) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g60))).get ([a8] : List (PortOrder.Rule (edge g60))).get 34 17 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g60) 34 :=
  LeafCertificates.relabel g60 g60 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg60at34) (by decide)

def g63 : Edges 19 := [(0,1), (0,8), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g64 : Edges 13 := [(1,0), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (6,9), (10,6), (11,10), (12,10)]

theorem boundg64 : Universal (edge g64) 15 :=
  combine_pieces g64 g17 g62 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 7 (by exact @boundg17) (by exact @boundg62) (by decide) (by decide)

noncomputable def a9roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g63) :=
  PortOrder.labelled g63 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests g1 g2 g64 g1) (PortOrder.four_bounds g1 g2 g64 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg64) (by exact @boundg1))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g63.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g64 g1) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg63at36 : Universal (edge g63) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g63))).get ([a9] : List (PortOrder.Rule (edge g63))).get 36 18 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g63) 36 :=
  LeafCertificates.relabel g63 g63 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg63at36) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow26
