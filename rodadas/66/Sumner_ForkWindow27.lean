import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren10
import Sumner_PilotChildren19
import Sumner_PilotChildren22
import Sumner_PilotChildren23
import Sumner_PilotChildren24
import Sumner_PortCases01
import Sumner_PortCases09
import Sumner_PortCases10
import Sumner_PortCases14
import Sumner_PortCases15
import Sumner_PortPilotPieces
import Sumner_PureSites02
import Sumner_PureSitesLayer06x01
import Sumner_PureSitesLayer07x02
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow27
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (13,12), (13,14), (13,15)]

def g1 : Edges 0 := []

def g2 : Edges 4 := [(1,0), (1,2), (3,2)]

def g3 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (6,5), (7,6), (7,8), (7,9)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 4 :=
  LeafCertificates.relabel g2 PortBatch.g8 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem boundg3 : Universal (edge g3) 12 :=
  LeafCertificates.relabel g3 PortBatch.g756 ([2, 1, 0, 3, 4, 7, 6, 5, 8, 9]).get true (by decide) (by decide) (by exact @PortBatch.boundg756) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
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

def g4 : Edges 17 := [(0,1), (0,8), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (14,12), (14,15), (14,16)]

def g5 : Edges 11 := [(1,0), (2,1), (2,3), (2,4), (6,5), (6,7), (8,6), (8,9), (8,10)]

def g6 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

def g7 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg6 : Universal (edge g6) 7 :=
  LeafCertificates.relabel g6 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg7 : Universal (edge g7) 8 :=
  LeafCertificates.relabel g7 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg5 : Universal (edge g5) 13 :=
  combine_pieces g5 g6 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    7 8 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

noncomputable def a1roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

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

def g8 : Edges 18 := [(0,1), (0,8), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g9 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g10 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg10 : Universal (edge g10) 10 :=
  LeafCertificates.relabel g10 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg9 : Universal (edge g9) 14 :=
  combine_pieces g9 g10 g6 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 7 (by exact @boundg10) (by exact @boundg6) (by decide) (by decide)

noncomputable def a2roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g8) :=
  PortOrder.labelled g8 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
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

def g11 : Edges 19 := [(0,1), (0,8), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g12 : Edges 13 := [(1,0), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (6,9), (10,6), (10,11), (10,12)]

def g13 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (5,6), (5,7)]

theorem boundg13 : Universal (edge g13) 12 :=
  LeafCertificates.relabel g13 PendantCases.g56 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PendantCases.boundg56) (by decide)

theorem boundg12 : Universal (edge g12) 15 :=
  combine_pieces g12 g13 g6 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 7 (by exact @boundg13) (by exact @boundg6) (by decide) (by decide)

noncomputable def a3roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g11) :=
  PortOrder.labelled g11 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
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

def g14 : Edges 16 := [(0,1), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (13,12), (14,13), (15,13)]

def roottargetg14at30 : Rooting (rev (edge g14)) :=
  ⟨1,([1, 1, 1, 2, 3, 4, 4, 1, 0, 8, 9, 10, 7, 12, 13, 13]).get,([1, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 5, 2, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg14at30 : Universal (edge g14) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g14) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg14at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case4 : Universal (edge g14) 30 :=
  LeafCertificates.relabel g14 g14 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg14at30) (by decide)

def g15 : Edges 17 := [(0,1), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (14,12), (15,14), (16,14)]

def roottargetg15at32 : Rooting (rev (edge g15)) :=
  ⟨1,([1, 1, 1, 2, 3, 4, 4, 1, 0, 8, 9, 10, 7, 12, 12, 14, 14]).get,([1, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 5, 2, 3, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg15at32 : Universal (edge g15) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g15) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg15at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case5 : Universal (edge g15) 32 :=
  LeafCertificates.relabel g15 g15 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg15at32) (by decide)

def g16 : Edges 18 := [(0,1), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g17 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

def g18 : Edges 11 := [(0,1), (2,1), (2,3), (3,4), (5,4), (6,4), (7,0), (7,8), (9,8), (9,10)]

theorem boundg17 : Universal (edge g17) 8 :=
  LeafCertificates.relabel g17 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg18 : Universal (edge g18) 16 :=
  LeafCertificates.relabel g18 SingleBranchCases.c1d17bcc8cc3e589c ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @SingleBranchCases.c63ec609e3ac2d314) (by decide)

def g16p7 : Rule (edge g16) :=
  labelled_rule g16 g17 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 16 (by exact @boundg17) (by exact @boundg18) (by decide) (by decide)

def g19 : Edges 4 := [(0,1), (2,1), (3,1)]

def g20 : Edges 12 := [(2,0), (2,3), (4,3), (4,5), (6,1), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg19 : Universal (edge g19) 6 :=
  LeafCertificates.relabel g19 DeferredCases.g6 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

def g21 : Edges 5 := [(1,0), (1,2), (3,2), (3,4)]

def g22 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg21 : Universal (edge g21) 8 :=
  LeafCertificates.relabel g21 NearLeaf.g35 ([2, 1, 0, 3, 4]).get true (by decide) (by decide) (by exact @NearLeaf.boundg35) (by decide)

theorem boundg22 : Universal (edge g22) 10 :=
  LeafCertificates.relabel g22 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg20 : Universal (edge g20) 15 :=
  combine_pieces g20 g21 g22 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg21) (by exact @boundg22) (by decide) (by decide)

noncomputable def a4roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g16) :=
  PortOrder.labelled g16 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests g1 g19 g20 g1) (PortOrder.four_bounds g1 g19 g20 g1 (by exact @boundg1) (by exact @boundg19) (by exact @boundg20) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g16.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g19 g20 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg16at34 : Universal (edge g16) 34 :=
  PortOrder.by_crossing ([g16p7] : List (Rule (edge g16))).get ([a4] : List (PortOrder.Rule (edge g16))).get 34 17 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g16) 34 :=
  LeafCertificates.relabel g16 g16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg16at34) (by decide)

def g23 : Edges 16 := [(0,1), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (13,12), (13,14), (13,15)]

def g24 : Edges 15 := [(0,1), (2,3), (4,3), (5,3), (6,1), (7,0), (7,8), (9,8), (9,10), (11,6), (12,11), (12,13), (12,14)]

def g25 : Edges 11 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6), (7,2), (8,7), (8,9), (8,10)]

def g26 : Edges 10 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6), (7,2)]

def g27 : Edges 8 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6), (7,2)]

def g28 : Edges 2 := []

theorem boundg27 : Universal (edge g27) 10 :=
  LeafCertificates.relabel g27 SingleBranchCases.cf62085cb20f99b0f ([1, 2, 3, 4, 5, 6, 7, 0]).get false (by decide) (by decide) (by exact @SingleBranchCases.c8a25717cdad9f157) (by decide)

theorem boundg28 : Universal (edge g28) 2 :=
  LeafCertificates.relabel g28 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg26 : Universal (edge g26) 10 :=
  combine_pieces g26 g27 g28 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    10 2 (by exact @boundg27) (by exact @boundg28) (by decide) (by decide)

def g25p8 : Rule (edge g25) :=
  labelled_rule g25 g1 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg26) (by decide) (by decide)

def g29 : Edges 4 := [(0,1), (2,1), (2,3)]

def g30 : Edges 6 := [(1,0), (2,1), (3,2), (3,4), (3,5)]

theorem boundg29 : Universal (edge g29) 4 :=
  LeafCertificates.relabel g29 g2 ([3, 2, 1, 0]).get false (by decide) (by decide) (by exact @boundg2) (by decide)

theorem boundg30 : Universal (edge g30) 8 :=
  LeafCertificates.relabel g30 PilotChildren.g906 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg906) (by decide)

def g25p0 : Rule (edge g25) :=
  labelled_rule g25 g29 g30 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @boundg29) (by exact @boundg30) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 16 :=
  by_window ([g25p8, g25p0] : List (Rule (edge g25))).get 16 0 8 (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 17 :=
  combine_pieces g24 g25 g19 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @boundg25) (by exact @boundg19) (by decide) (by decide)

def g23p2 : Rule (edge g23) :=
  labelled_rule g23 g1 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg1) (by exact @boundg24) (by decide) (by decide)

def g31 : Edges 11 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (8,9), (8,10)]

def g32 : Edges 10 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6)]

def g33 : Edges 8 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6)]

def g34 : Edges 7 := [(1,2), (3,2), (4,2), (5,0), (6,5)]

theorem boundg34 : Universal (edge g34) 7 :=
  LeafCertificates.relabel g34 NearLeaf.g26 ([1, 3, 2, 4, 5, 0, 6]).get true (by decide) (by decide) (by exact @NearLeaf.boundg26) (by decide)

def g33p1 : Rule (edge g33) :=
  labelled_rule g33 g1 g34 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg34) (by decide) (by decide)

def g35 : Edges 4 := [(1,0), (2,0), (3,2)]

def g36 : Edges 3 := [(1,0), (2,0)]

theorem boundg35 : Universal (edge g35) 4 :=
  LeafCertificates.relabel g35 PortPilot.g29 ([1, 2, 0, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

theorem boundg36 : Universal (edge g36) 4 :=
  LeafCertificates.relabel g36 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

def g33p2 : Rule (edge g33) :=
  labelled_rule g33 g35 g36 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 4 (by exact @boundg35) (by exact @boundg36) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 11 :=
  by_window ([g33p1, g33p2] : List (Rule (edge g33))).get 11 0 4 (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 11 :=
  combine_pieces g32 g33 g28 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg33) (by exact @boundg28) (by decide) (by decide)

def g31p8 : Rule (edge g31) :=
  labelled_rule g31 g1 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg1) (by exact @boundg32) (by decide) (by decide)

def g37 : Edges 4 := [(1,0), (1,2), (1,3)]

def g38 : Edges 6 := [(1,0), (1,2), (2,3), (4,3), (5,3)]

theorem boundg37 : Universal (edge g37) 6 :=
  LeafCertificates.relabel g37 g19 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg19) (by decide)

theorem boundg38 : Universal (edge g38) 8 :=
  LeafCertificates.relabel g38 PilotChildren.g862 ([5, 4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

def g31p6 : Rule (edge g31) :=
  labelled_rule g31 g37 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @boundg37) (by exact @boundg38) (by decide) (by decide)

def g39 : Edges 3 := [(0,1), (0,2)]

def g40 : Edges 7 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0)]

theorem boundg39 : Universal (edge g39) 4 :=
  LeafCertificates.relabel g39 g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg36) (by decide)

theorem boundg40 : Universal (edge g40) 10 :=
  LeafCertificates.relabel g40 PureSites.g137 ([0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @PureSites.boundg137) (by decide)

def g31p7 : Rule (edge g31) :=
  labelled_rule g31 g39 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg39) (by exact @boundg40) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 16 :=
  by_window ([g31p8, g31p6, g31p7] : List (Rule (edge g31))).get 16 0 8 (by decide) (by decide)

def g23p0 : Rule (edge g23) :=
  labelled_rule g23 g29 g31 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @boundg29) (by exact @boundg31) (by decide) (by decide)

def g41 : Edges 10 := [(0,1), (1,2), (3,2), (4,2), (6,5), (7,6), (7,8), (7,9)]

theorem boundg41 : Universal (edge g41) 12 :=
  LeafCertificates.relabel g41 PortBatch.g575 ([8, 7, 6, 5, 9, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg575) (by decide)

noncomputable def a5roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g23) :=
  PortOrder.labelled g23 (PortOrder.four 4 0 10 0) (PortOrder.four 4 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g29 g1 g41 g1) (PortOrder.four_bounds g29 g1 g41 g1 (by exact @boundg29) (by exact @boundg1) (by exact @boundg41) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g23.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g29 g1 g41 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg23at30 : Universal (edge g23) 30 :=
  PortOrder.by_crossing ([g23p2, g23p0] : List (Rule (edge g23))).get ([a5] : List (PortOrder.Rule (edge g23))).get 30 15 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g23) 30 :=
  LeafCertificates.relabel g23 g23 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg23at30) (by decide)

def g42 : Edges 17 := [(0,1), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (14,12), (14,15), (14,16)]

def g43 : Edges 16 := [(0,1), (2,3), (4,3), (5,3), (6,1), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (13,11), (13,14), (13,15)]

def g44 : Edges 12 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6), (7,2), (7,8), (9,7), (9,10), (9,11)]

def g45 : Edges 11 := [(0,1), (2,1), (4,3), (4,5), (6,2), (6,7), (8,6), (8,9), (8,10)]

def g46 : Edges 8 := [(0,1), (2,1), (3,2), (3,4), (5,3), (5,6), (5,7)]

def g47 : Edges 3 := [(1,0), (1,2)]

def g48 : Edges 7 := [(0,1), (2,1), (3,2), (3,4)]

theorem boundg48 : Universal (edge g48) 7 :=
  LeafCertificates.relabel g48 SingleBranchCases.c2f47caf7cc521968 ([1, 0, 4, 5, 6, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.c7510264fea5dbd70) (by decide)

def g46p5 : Rule (edge g46) :=
  labelled_rule g46 g1 g48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg48) (by decide) (by decide)

def g49 : Edges 4 := [(0,1), (2,1)]

theorem boundg49 : Universal (edge g49) 4 :=
  LeafCertificates.relabel g49 DeferredCases.g56 ([2, 1, 3, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg56) (by decide)

def g46p3 : Rule (edge g46) :=
  labelled_rule g46 g39 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg39) (by exact @boundg49) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 11 :=
  by_window ([g46p5, g46p3] : List (Rule (edge g46))).get 11 0 4 (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 4 :=
  LeafCertificates.relabel g47 g39 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg39) (by decide)

theorem boundg45 : Universal (edge g45) 12 :=
  combine_pieces g45 g46 g47 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg46) (by exact @boundg47) (by decide) (by decide)

def g44p3 : Rule (edge g44) :=
  labelled_rule g44 g1 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg1) (by exact @boundg45) (by decide) (by decide)

def g50 : Edges 8 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6)]

theorem boundg50 : Universal (edge g50) 8 :=
  LeafCertificates.relabel g50 SingleBranchCases.ceffb5f764ef9e56f ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @SingleBranchCases.c45cc1cbc7225561e) (by decide)

def g44p7 : Rule (edge g44) :=
  labelled_rule g44 g39 g50 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg39) (by exact @boundg50) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 16 :=
  by_window ([g44p3, g44p7] : List (Rule (edge g44))).get 16 0 8 (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 18 :=
  combine_pieces g43 g44 g19 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @boundg44) (by exact @boundg19) (by decide) (by decide)

def g42p2 : Rule (edge g42) :=
  labelled_rule g42 g1 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg43) (by decide) (by decide)

def g51 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg51 : Universal (edge g51) 7 :=
  LeafCertificates.relabel g51 g6 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg6) (by decide)

def g42p7 : Rule (edge g42) :=
  labelled_rule g42 g51 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 16 (by exact @boundg51) (by exact @boundg18) (by decide) (by decide)

theorem targetg42at32 : Universal (edge g42) 32 :=
  by_window ([g42p2, g42p7] : List (Rule (edge g42))).get 32 0 16 (by decide) (by decide)

theorem case8 : Universal (edge g42) 32 :=
  LeafCertificates.relabel g42 g42 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg42at32) (by decide)

def g52 : Edges 18 := [(0,1), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g53 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg53 : Universal (edge g53) 8 :=
  LeafCertificates.relabel g53 g7 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg7) (by decide)

def g52p7 : Rule (edge g52) :=
  labelled_rule g52 g53 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 16 (by exact @boundg53) (by exact @boundg18) (by decide) (by decide)

def g54 : Edges 12 := [(2,0), (2,3), (4,3), (4,5), (6,1), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg54 : Universal (edge g54) 15 :=
  combine_pieces g54 g21 g10 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg21) (by exact @boundg10) (by decide) (by decide)

noncomputable def a6roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g52) :=
  PortOrder.labelled g52 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests g1 g19 g54 g1) (PortOrder.four_bounds g1 g19 g54 g1 (by exact @boundg1) (by exact @boundg19) (by exact @boundg54) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g52.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g19 g54 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg52at34 : Universal (edge g52) 34 :=
  PortOrder.by_crossing ([g52p7] : List (Rule (edge g52))).get ([a6] : List (PortOrder.Rule (edge g52))).get 34 17 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g52) 34 :=
  LeafCertificates.relabel g52 g52 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg52at34) (by decide)

def g55 : Edges 16 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (13,12), (14,13), (15,13)]

def targetg55at30grade : Fin 16 → ℕ := ([0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g56 : Edges 1 := []

theorem boundg56 : Universal (edge g56) 1 :=
  LeafCertificates.relabel g56 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

theorem targetg55at30mid : PortOrder.Middle (edge g55) 30 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g55) targetg55at30grade 30 14 16 {4}
    [(3,4,true,0), (5,4,true,0), (2,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (8,0,false,0), (12,7,false,0), (9,8,true,0), (13,12,false,0), (10,9,false,0), (14,13,false,0), (15,13,false,0), (11,10,true,0), (6,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g55) (edge g56) targetg55at30grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg56) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g57 : Edges 15 := [(1,2), (3,2), (3,4), (3,5), (7,0), (7,8), (9,8), (9,10), (11,6), (12,11), (13,12), (14,12)]

def g58 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7)]

theorem boundg58 : Universal (edge g58) 11 :=
  LeafCertificates.relabel g58 PortBatch.g562 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg562) (by decide)

theorem boundg57 : Universal (edge g57) 16 :=
  combine_pieces g57 g21 g58 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg21) (by exact @boundg58) (by decide) (by decide)

def g55p1 : Rule (edge g55) :=
  labelled_rule g55 g57 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg57) (by exact @boundg1) (by decide) (by decide)

def g59 : Edges 15 := [(0,1), (3,2), (3,4), (3,5), (6,1), (7,0), (7,8), (9,8), (9,10), (11,6), (12,11), (13,12), (14,12)]

def g60 : Edges 11 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6), (7,2), (8,7), (9,8), (10,8)]

def g61 : Edges 10 := [(0,1), (2,1), (3,0), (3,4), (6,2), (7,6), (8,7), (9,7)]

def g62 : Edges 9 := [(0,1), (2,1), (3,0), (3,4), (5,2), (6,5), (7,6), (8,6)]

theorem boundg62 : Universal (edge g62) 10 :=
  LeafCertificates.relabel g62 SingleBranchCases.ceb002137545c53f6 ([7, 1, 2, 0, 8, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @SingleBranchCases.cf52a2e29dec8d5be) (by decide)

theorem boundg61 : Universal (edge g61) 10 :=
  combine_pieces g61 g62 g56 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 1 (by exact @boundg62) (by exact @boundg56) (by decide) (by decide)

def g60p5 : Rule (edge g60) :=
  labelled_rule g60 g1 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg61) (by decide) (by decide)

def g63 : Edges 6 := [(1,0), (2,1), (3,2), (4,3), (5,3)]

theorem boundg63 : Universal (edge g63) 7 :=
  LeafCertificates.relabel g63 PortBatch.g584 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

def g60p0 : Rule (edge g60) :=
  labelled_rule g60 g29 g63 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg29) (by exact @boundg63) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 14 :=
  by_window ([g60p5, g60p0] : List (Rule (edge g60))).get 14 0 7 (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 17 :=
  combine_pieces g59 g60 g37 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 6 (by exact @boundg60) (by exact @boundg37) (by decide) (by decide)

def g55p2 : Rule (edge g55) :=
  labelled_rule g55 g1 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg1) (by exact @boundg59) (by decide) (by decide)

theorem targetg55at30 : Universal (edge g55) 30 :=
  ScoreSeed.by_scores ([g55p1, g55p2] : List (Rule (edge g55))).get 30 14 16 (by decide) targetg55at30mid

theorem case10 : Universal (edge g55) 30 :=
  LeafCertificates.relabel g55 g55 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg55at30) (by decide)

def g64 : Edges 17 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (14,12), (15,14), (16,14)]

def targetg64at32grade : Fin 17 → ℕ := ([0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg64at32mid : PortOrder.Middle (edge g64) 32 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g64) targetg64at32grade 32 14 17 {4}
    [(3,4,true,0), (5,4,true,0), (2,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (8,0,false,0), (12,7,false,0), (9,8,true,0), (13,12,true,0), (14,12,false,0), (10,9,false,0), (15,14,false,0), (11,10,true,0), (16,14,false,0), (6,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g64) (edge g56) targetg64at32grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg56) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g65 : Edges 16 := [(1,2), (3,2), (3,4), (3,5), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (13,11), (14,13), (15,13)]

def g66 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (8,6), (9,8), (10,8)]

def g67 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

def g68 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

theorem boundg67 : Universal (edge g67) 8 :=
  LeafCertificates.relabel g67 NearLeaf.g16 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

theorem boundg68 : Universal (edge g68) 8 :=
  LeafCertificates.relabel g68 g17 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg17) (by decide)

theorem boundg66 : Universal (edge g66) 13 :=
  combine_pieces g66 g67 g68 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg67) (by exact @boundg68) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 18 :=
  combine_pieces g65 g21 g66 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @boundg21) (by exact @boundg66) (by decide) (by decide)

def g64p1 : Rule (edge g64) :=
  labelled_rule g64 g65 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg65) (by exact @boundg1) (by decide) (by decide)

def g69 : Edges 16 := [(0,1), (3,2), (3,4), (3,5), (6,1), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (13,11), (14,13), (15,13)]

def g70 : Edges 12 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6), (7,2), (7,8), (9,7), (10,9), (11,9)]

def g71 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,4), (6,4)]

def g72 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg72 : Universal (edge g72) 4 :=
  LeafCertificates.relabel g72 g35 ([3, 2, 0, 1]).get true (by decide) (by decide) (by exact @boundg35) (by decide)

def g71p4 : Rule (edge g71) :=
  labelled_rule g71 g28 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg28) (by exact @boundg72) (by decide) (by decide)

def g73 : Edges 6 := [(1,0), (2,1), (2,3), (4,2), (5,4)]

theorem boundg73 : Universal (edge g73) 6 :=
  LeafCertificates.relabel g73 PilotChildren.g727 ([4, 0, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PilotChildren.boundg727) (by decide)

def g71p5 : Rule (edge g71) :=
  labelled_rule g71 g1 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg73) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 8 :=
  by_window ([g71p4, g71p5] : List (Rule (edge g71))).get 8 0 4 (by decide) (by decide)

def g70p0 : Rule (edge g70) :=
  labelled_rule g70 g29 g71 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @boundg29) (by exact @boundg71) (by decide) (by decide)

def g74 : Edges 11 := [(0,1), (2,1), (4,3), (4,5), (6,2), (6,7), (8,6), (9,8), (10,8)]

def g75 : Edges 8 := [(0,1), (2,1), (3,2), (3,4), (5,3), (6,5), (7,5)]

def g76 : Edges 5 := [(0,1), (2,1), (3,2), (3,4)]

theorem boundg76 : Universal (edge g76) 5 :=
  LeafCertificates.relabel g76 PilotChildren.g854 ([4, 3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PilotChildren.boundg854) (by decide)

def g75p5 : Rule (edge g75) :=
  labelled_rule g75 g28 g76 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg28) (by exact @boundg76) (by decide) (by decide)

def g75p0 : Rule (edge g75) :=
  labelled_rule g75 g1 g71 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg71) (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 10 :=
  by_window ([g75p5, g75p0] : List (Rule (edge g75))).get 10 0 5 (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 12 :=
  combine_pieces g74 g75 g47 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 4 (by exact @boundg75) (by exact @boundg47) (by decide) (by decide)

def g70p3 : Rule (edge g70) :=
  labelled_rule g70 g1 g74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg1) (by exact @boundg74) (by decide) (by decide)

theorem boundg70 : Universal (edge g70) 16 :=
  by_window ([g70p0, g70p3] : List (Rule (edge g70))).get 16 0 8 (by decide) (by decide)

theorem boundg69 : Universal (edge g69) 18 :=
  combine_pieces g69 g70 g37 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @boundg70) (by exact @boundg37) (by decide) (by decide)

def g64p2 : Rule (edge g64) :=
  labelled_rule g64 g1 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg69) (by decide) (by decide)

theorem targetg64at32 : Universal (edge g64) 32 :=
  ScoreSeed.by_scores ([g64p1, g64p2] : List (Rule (edge g64))).get 32 14 17 (by decide) targetg64at32mid

theorem case11 : Universal (edge g64) 32 :=
  LeafCertificates.relabel g64 g64 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg64at32) (by decide)

def g77 : Edges 18 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg77at34grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0]).get

theorem targetg77at34mid : PortOrder.Middle (edge g77) 34 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g77) targetg77at34grade 34 14 18 {12}
    [(7,12,true,0), (13,12,true,0), (15,12,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (8,0,false,0), (3,2,true,0), (9,8,true,0), (4,3,false,0), (10,9,false,0), (5,4,true,0), (6,4,true,0), (11,10,true,0), (16,15,false,0), (17,15,false,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g77) (edge g56) targetg77at34grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @boundg56) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g78 : Edges 17 := [(0,1), (3,2), (3,4), (3,5), (6,1), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g79 : Edges 13 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6), (7,2), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g80 : Edges 12 := [(0,1), (2,1), (4,3), (4,5), (6,2), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g81 : Edges 9 := [(0,1), (2,1), (3,2), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g82 : Edges 5 := [(0,1), (2,1)]

theorem boundg82 : Universal (edge g82) 5 :=
  LeafCertificates.relabel g82 PilotChildren.g356 ([3, 0, 4, 1, 2]).get true (by decide) (by decide) (by exact @PilotChildren.boundg356) (by decide)

def g81p3 : Rule (edge g81) :=
  labelled_rule g81 g36 g82 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg36) (by exact @boundg82) (by decide) (by decide)

def g83 : Edges 6 := [(0,1), (2,1), (3,2), (3,4), (3,5)]

theorem boundg83 : Universal (edge g83) 8 :=
  LeafCertificates.relabel g83 g38 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg38) (by decide)

def g81p6 : Rule (edge g81) :=
  labelled_rule g81 g28 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg28) (by exact @boundg83) (by decide) (by decide)

def g84 : Edges 8 := [(0,1), (2,1), (3,2), (3,4), (3,5), (6,3), (7,6)]

def g85 : Edges 2 := [(1,0)]

theorem boundg85 : Universal (edge g85) 2 :=
  LeafCertificates.relabel g85 DeferredCases.g3 ([1, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

def g84p3 : Rule (edge g84) :=
  labelled_rule g84 g85 g82 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg85) (by exact @boundg82) (by decide) (by decide)

def g86 : Edges 7 := [(1,0), (2,1), (2,3), (2,4), (5,2), (6,5)]

theorem boundg86 : Universal (edge g86) 9 :=
  LeafCertificates.relabel g86 PilotChildren.g724 ([5, 0, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PilotChildren.boundg724) (by decide)

def g84p0 : Rule (edge g84) :=
  labelled_rule g84 g1 g86 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg1) (by exact @boundg86) (by decide) (by decide)

def g84p6 : Rule (edge g84) :=
  labelled_rule g84 g56 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0]).get
    1 8 (by exact @boundg56) (by exact @boundg83) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 10 :=
  by_window ([g84p3, g84p0, g84p6] : List (Rule (edge g84))).get 10 0 5 (by decide) (by decide)

def g81p7 : Rule (edge g81) :=
  labelled_rule g81 g1 g84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg84) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 12 :=
  by_window ([g81p3, g81p6, g81p7] : List (Rule (edge g81))).get 12 0 5 (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 13 :=
  combine_pieces g80 g81 g47 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg81) (by exact @boundg47) (by decide) (by decide)

def g79p3 : Rule (edge g79) :=
  labelled_rule g79 g1 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg1) (by exact @boundg80) (by decide) (by decide)

def g87 : Edges 9 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6)]

theorem boundg87 : Universal (edge g87) 9 :=
  LeafCertificates.relabel g87 PureSites.g2006 ([4, 5, 6, 3, 0, 1, 2, 7, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg2006) (by decide)

def g79p7 : Rule (edge g79) :=
  labelled_rule g79 g36 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg36) (by exact @boundg87) (by decide) (by decide)

def g88 : Edges 6 := [(0,1), (2,0), (2,3), (4,3), (4,5)]

theorem boundg88 : Universal (edge g88) 8 :=
  LeafCertificates.relabel g88 PureSites.g1457 ([1, 2, 0, 3, 4, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg1457) (by decide)

def g79p2 : Rule (edge g79) :=
  labelled_rule g79 g17 g88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 8 (by exact @boundg17) (by exact @boundg88) (by decide) (by decide)

theorem boundg79 : Universal (edge g79) 17 :=
  by_window ([g79p3, g79p7, g79p2] : List (Rule (edge g79))).get 17 0 8 (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 19 :=
  combine_pieces g78 g79 g37 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 6 (by exact @boundg79) (by exact @boundg37) (by decide) (by decide)

def g77p2 : Rule (edge g77) :=
  labelled_rule g77 g1 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg1) (by exact @boundg78) (by decide) (by decide)

def g89 : Edges 17 := [(1,2), (3,2), (3,4), (3,5), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g90 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg90 : Universal (edge g90) 15 :=
  combine_pieces g90 g67 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg67) (by exact @boundg22) (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 20 :=
  combine_pieces g89 g21 g90 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 15 (by exact @boundg21) (by exact @boundg90) (by decide) (by decide)

def g77p1 : Rule (edge g77) :=
  labelled_rule g77 g89 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @boundg89) (by exact @boundg1) (by decide) (by decide)

theorem targetg77at34 : Universal (edge g77) 34 :=
  ScoreSeed.by_scores ([g77p2, g77p1] : List (Rule (edge g77))).get 34 14 18 (by decide) targetg77at34mid

theorem case12 : Universal (edge g77) 34 :=
  LeafCertificates.relabel g77 g77 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg77at34) (by decide)

def g91 : Edges 19 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g92 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

def g93 : Edges 11 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,0), (7,8), (9,8), (9,10)]

theorem boundg92 : Universal (edge g92) 10 :=
  LeafCertificates.relabel g92 g22 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg22) (by decide)

theorem boundg93 : Universal (edge g93) 19 :=
  LeafCertificates.relabel g93 PureSites.g1788 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg1788) (by decide)

def g91p7 : Rule (edge g91) :=
  labelled_rule g91 g92 g93 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 19 (by exact @boundg92) (by exact @boundg93) (by decide) (by decide)

def g94 : Edges 13 := [(2,0), (2,3), (4,3), (4,5), (6,1), (6,7), (6,8), (6,9), (10,6), (11,10), (12,10)]

def g95 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (6,5), (7,5)]

theorem boundg95 : Universal (edge g95) 12 :=
  LeafCertificates.relabel g95 PortBatch.g837 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg837) (by decide)

theorem boundg94 : Universal (edge g94) 16 :=
  combine_pieces g94 g95 g21 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg95) (by exact @boundg21) (by decide) (by decide)

noncomputable def a7roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g91) :=
  PortOrder.labelled g91 (PortOrder.four 0 4 13 0) (PortOrder.four 0 6 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests g1 g37 g94 g1) (PortOrder.four_bounds g1 g37 g94 g1 (by exact @boundg1) (by exact @boundg37) (by exact @boundg94) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g91.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g37 g94 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g96 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (6,9), (10,6), (11,10), (12,10)]

theorem boundg96 : Universal (edge g96) 16 :=
  combine_pieces g96 g95 g67 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg95) (by exact @boundg67) (by decide) (by decide)

noncomputable def a8roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 13 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g91) :=
  PortOrder.labelled g91 (PortOrder.four 4 0 13 0) (PortOrder.four 4 0 16 0) (PortOrder.four 17 0 16 0)
    (PortOrder.forests g29 g1 g96 g1) (PortOrder.four_bounds g29 g1 g96 g1 (by exact @boundg29) (by exact @boundg1) (by exact @boundg96) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g91.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g29 g1 g96 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg91at36 : Universal (edge g91) 36 :=
  PortOrder.by_crossing ([g91p7] : List (Rule (edge g91))).get ([a7, a8] : List (PortOrder.Rule (edge g91))).get 36 18 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g91) 36 :=
  LeafCertificates.relabel g91 g91 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg91at36) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow27
