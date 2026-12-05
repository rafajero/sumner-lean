import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer06x02
import Sumner_PortCases06
import Sumner_PortCases12
import Sumner_PortCases15
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer05x02
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow23
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (11,9), (12,0), (13,12), (14,13), (15,13)]

def roottargetg0at30 : Rooting (rev (edge g0)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 6, 0, 9, 9, 0, 12, 13, 13]).get,([0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 2, 1, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem targetg0at30 : Universal (edge g0) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g0) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg0at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case0 : Universal (edge g0) 30 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg0at30) (by decide)

def g1 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (11,9), (12,0), (12,13), (14,12), (15,14), (16,14)]

def roottargetg1at32 : Rooting (rev (edge g1)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 6, 0, 9, 9, 0, 12, 12, 14, 14]).get,([0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 2, 1, 2, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem targetg1at32 : Universal (edge g1) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g1) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg1at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case1 : Universal (edge g1) 32 :=
  LeafCertificates.relabel g1 g1 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg1at32) (by decide)

def g2 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g3 : Edges 0 := []

def g4 : Edges 3 := [(1,0), (2,0)]

def g5 : Edges 13 := [(0,1), (2,1), (3,1), (5,4), (6,4), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg3 : Universal (edge g3) 0 :=
  LeafCertificates.relabel g3 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg4 : Universal (edge g4) 4 :=
  LeafCertificates.relabel g4 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

def g6 : Edges 4 := [(0,1), (2,1), (3,1)]

def g7 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg6 : Universal (edge g6) 6 :=
  LeafCertificates.relabel g6 DeferredCases.g6 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

def g8 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg8 : Universal (edge g8) 8 :=
  LeafCertificates.relabel g8 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg7 : Universal (edge g7) 10 :=
  combine_pieces g7 g8 g4 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg8) (by exact @boundg4) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 14 :=
  combine_pieces g5 g6 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g2) :=
  PortOrder.labelled g2 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests g3 g4 g5 g3) (PortOrder.four_bounds g3 g4 g5 g3 (by exact @boundg3) (by exact @boundg4) (by exact @boundg5) (by exact @boundg3))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g4 g5 g3) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g9 : Edges 2 := []

def g10 : Edges 14 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (8,10), (11,8), (12,11), (13,11)]

theorem boundg9 : Universal (edge g9) 2 :=
  LeafCertificates.relabel g9 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

def g11 : Edges 10 := [(0,1), (2,1), (3,1), (4,5), (4,6), (7,4), (8,7), (9,7)]

theorem boundg11 : Universal (edge g11) 12 :=
  combine_pieces g11 g6 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg6) (by exact @boundg8) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 16 :=
  combine_pieces g10 g6 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg6) (by exact @boundg11) (by decide) (by decide)

noncomputable def a1roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g2) :=
  PortOrder.labelled g2 (PortOrder.four 2 0 14 0) (PortOrder.four 2 0 16 0) (PortOrder.four 16 0 16 0)
    (PortOrder.forests g9 g3 g10 g3) (PortOrder.four_bounds g9 g3 g10 g3 (by exact @boundg9) (by exact @boundg3) (by exact @boundg10) (by exact @boundg3))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g3 g10 g3) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg2at34 : Universal (edge g2) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2))).get ([a0, a1] : List (PortOrder.Rule (edge g2))).get 34 17 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g2) 34 :=
  LeafCertificates.relabel g2 g2 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg2at34) (by decide)

def g12 : Edges 19 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g13 : Edges 14 := [(0,1), (2,1), (3,1), (5,4), (6,4), (7,8), (7,9), (7,10), (11,7), (12,11), (13,11)]

def g14 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

def g15 : Edges 7 := [(0,1), (2,1), (3,1), (5,4), (6,4)]

theorem boundg14 : Universal (edge g14) 10 :=
  LeafCertificates.relabel g14 PortBatch.g843 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg15 : Universal (edge g15) 8 :=
  LeafCertificates.relabel g15 PortBatch.g655 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg13 : Universal (edge g13) 15 :=
  combine_pieces g13 g14 g15 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg14) (by exact @boundg15) (by decide) (by decide)

noncomputable def a2roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g12) :=
  PortOrder.labelled g12 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests g3 g4 g13 g3) (PortOrder.four_bounds g3 g4 g13 g3 (by exact @boundg3) (by exact @boundg4) (by exact @boundg13) (by exact @boundg3))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g12.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g4 g13 g3) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g16 : Edges 15 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (8,10), (8,11), (12,8), (13,12), (14,12)]

def g17 : Edges 8 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5)]

theorem boundg17 : Universal (edge g17) 10 :=
  LeafCertificates.relabel g17 NearLeaf.g11 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @NearLeaf.boundg11) (by decide)

theorem boundg16 : Universal (edge g16) 17 :=
  combine_pieces g16 g14 g17 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg14) (by exact @boundg17) (by decide) (by decide)

noncomputable def a3roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g12) :=
  PortOrder.labelled g12 (PortOrder.four 2 0 15 0) (PortOrder.four 2 0 17 0) (PortOrder.four 17 0 17 0)
    (PortOrder.forests g9 g3 g16 g3) (PortOrder.four_bounds g9 g3 g16 g3 (by exact @boundg9) (by exact @boundg3) (by exact @boundg16) (by exact @boundg3))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g12.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g3 g16 g3) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg12at36 : Universal (edge g12) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g12))).get ([a2, a3] : List (PortOrder.Rule (edge g12))).get 36 18 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g12) 36 :=
  LeafCertificates.relabel g12 g12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg12at36) (by decide)

def g18 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (11,9), (12,0), (13,12), (13,14), (13,15)]

def g19 : Edges 11 := [(0,1), (2,1), (3,1), (5,4), (6,4), (8,7), (8,9), (8,10)]

theorem boundg19 : Universal (edge g19) 12 :=
  LeafCertificates.relabel g19 SingleBranchCases.c78d47a8e9917fd50 ([6, 5, 7, 8, 9, 0, 10, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @SingleBranchCases.caed3f8a6bd319c76) (by decide)

noncomputable def a4roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g18) :=
  PortOrder.labelled g18 (PortOrder.four 0 3 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g3 g4 g19 g3) (PortOrder.four_bounds g3 g4 g19 g3 (by exact @boundg3) (by exact @boundg4) (by exact @boundg19) (by exact @boundg3))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g18.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g4 g19 g3) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g20 : Edges 12 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (9,8), (9,10), (9,11)]

theorem boundg20 : Universal (edge g20) 14 :=
  LeafCertificates.relabel g20 SingleBranchCases.c499c02101933df31 ([2, 1, 3, 4, 6, 5, 7, 8, 0, 9, 10, 11]).get false (by decide) (by decide) (by exact @SingleBranchCases.cb2126c31513eb970) (by decide)

noncomputable def a5roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g18) :=
  PortOrder.labelled g18 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g9 g3 g20 g3) (PortOrder.four_bounds g9 g3 g20 g3 (by exact @boundg9) (by exact @boundg3) (by exact @boundg20) (by exact @boundg3))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g18.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g3 g20 g3) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg18at30 : Universal (edge g18) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g18))).get ([a4, a5] : List (PortOrder.Rule (edge g18))).get 30 15 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g18) 30 :=
  LeafCertificates.relabel g18 g18 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg18at30) (by decide)

def g21 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (11,9), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g22 : Edges 12 := [(0,1), (2,1), (3,1), (5,4), (6,4), (7,8), (9,7), (9,10), (9,11)]

def g23 : Edges 8 := [(1,0), (2,0), (3,4), (5,3), (5,6), (5,7)]

theorem boundg23 : Universal (edge g23) 9 :=
  LeafCertificates.relabel g23 PureSites.g1557 ([6, 5, 7, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1557) (by decide)

theorem boundg22 : Universal (edge g22) 13 :=
  combine_pieces g22 g6 g23 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg6) (by exact @boundg23) (by decide) (by decide)

noncomputable def a6roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g21) :=
  PortOrder.labelled g21 (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g3 g4 g22 g3) (PortOrder.four_bounds g3 g4 g22 g3 (by exact @boundg3) (by exact @boundg4) (by exact @boundg22) (by exact @boundg3))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g21.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g4 g22 g3) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g24 : Edges 13 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (10,8), (10,11), (10,12)]

def g25 : Edges 9 := [(0,1), (2,1), (3,1), (4,5), (6,4), (6,7), (6,8)]

theorem boundg25 : Universal (edge g25) 11 :=
  LeafCertificates.relabel g25 PureSites.g1363 ([5, 6, 7, 8, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1363) (by decide)

theorem boundg24 : Universal (edge g24) 15 :=
  combine_pieces g24 g6 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg6) (by exact @boundg25) (by decide) (by decide)

noncomputable def a7roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g21) :=
  PortOrder.labelled g21 (PortOrder.four 2 0 13 0) (PortOrder.four 2 0 15 0) (PortOrder.four 15 0 15 0)
    (PortOrder.forests g9 g3 g24 g3) (PortOrder.four_bounds g9 g3 g24 g3 (by exact @boundg9) (by exact @boundg3) (by exact @boundg24) (by exact @boundg3))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g21.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g3 g24 g3) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg21at32 : Universal (edge g21) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g21))).get ([a6, a7] : List (PortOrder.Rule (edge g21))).get 32 16 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g21) 32 :=
  LeafCertificates.relabel g21 g21 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg21at32) (by decide)

def g26 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g27 : Edges 13 := [(0,1), (2,1), (3,1), (5,4), (6,4), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g28 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g29 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg29 : Universal (edge g29) 8 :=
  LeafCertificates.relabel g29 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg28 : Universal (edge g28) 10 :=
  combine_pieces g28 g29 g4 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg29) (by exact @boundg4) (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 14 :=
  combine_pieces g27 g6 g28 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg6) (by exact @boundg28) (by decide) (by decide)

noncomputable def a8roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g26) :=
  PortOrder.labelled g26 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests g3 g4 g27 g3) (PortOrder.four_bounds g3 g4 g27 g3 (by exact @boundg3) (by exact @boundg4) (by exact @boundg27) (by exact @boundg3))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g26.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g4 g27 g3) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g30 : Edges 14 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g31 : Edges 10 := [(0,1), (2,1), (3,1), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg31 : Universal (edge g31) 12 :=
  combine_pieces g31 g6 g29 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg6) (by exact @boundg29) (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 16 :=
  combine_pieces g30 g6 g31 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg6) (by exact @boundg31) (by decide) (by decide)

noncomputable def a9roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g26) :=
  PortOrder.labelled g26 (PortOrder.four 2 0 14 0) (PortOrder.four 2 0 16 0) (PortOrder.four 16 0 16 0)
    (PortOrder.forests g9 g3 g30 g3) (PortOrder.four_bounds g9 g3 g30 g3 (by exact @boundg9) (by exact @boundg3) (by exact @boundg30) (by exact @boundg3))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g26.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g3 g30 g3) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg26at34 : Universal (edge g26) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g26))).get ([a8, a9] : List (PortOrder.Rule (edge g26))).get 34 17 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g26) 34 :=
  LeafCertificates.relabel g26 g26 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg26at34) (by decide)

def g32 : Edges 19 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g33 : Edges 14 := [(0,1), (2,1), (3,1), (5,4), (6,4), (7,8), (7,9), (7,10), (11,7), (11,12), (11,13)]

def g34 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

theorem boundg34 : Universal (edge g34) 10 :=
  LeafCertificates.relabel g34 PendantCases.g648 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg33 : Universal (edge g33) 15 :=
  combine_pieces g33 g34 g15 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg34) (by exact @boundg15) (by decide) (by decide)

noncomputable def a10roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g32) :=
  PortOrder.labelled g32 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests g3 g4 g33 g3) (PortOrder.four_bounds g3 g4 g33 g3 (by exact @boundg3) (by exact @boundg4) (by exact @boundg33) (by exact @boundg3))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g32.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g4 g33 g3) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g35 : Edges 15 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (8,10), (8,11), (12,8), (12,13), (12,14)]

theorem boundg35 : Universal (edge g35) 17 :=
  combine_pieces g35 g34 g17 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg34) (by exact @boundg17) (by decide) (by decide)

noncomputable def a11roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g32) :=
  PortOrder.labelled g32 (PortOrder.four 2 0 15 0) (PortOrder.four 2 0 17 0) (PortOrder.four 17 0 17 0)
    (PortOrder.forests g9 g3 g35 g3) (PortOrder.four_bounds g9 g3 g35 g3 (by exact @boundg9) (by exact @boundg3) (by exact @boundg35) (by exact @boundg3))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g32.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g3 g35 g3) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg32at36 : Universal (edge g32) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g32))).get ([a10, a11] : List (PortOrder.Rule (edge g32))).get 36 18 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g32) 36 :=
  LeafCertificates.relabel g32 g32 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg32at36) (by decide)

def g36 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (13,12), (14,13), (15,13)]

def g37 : Edges 12 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (10,9), (11,9)]

theorem boundg37 : Universal (edge g37) 13 :=
  LeafCertificates.relabel g37 SingleBranchCases.c56badc2c619df6ed ([5, 4, 6, 7, 0, 8, 9, 10, 11, 1, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.cecb7285ce531ad4d) (by decide)

noncomputable def a12roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g36) :=
  PortOrder.labelled g36 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g3 g9 g37 g3) (PortOrder.four_bounds g3 g9 g37 g3 (by exact @boundg3) (by exact @boundg9) (by exact @boundg37) (by exact @boundg3))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g36.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g9 g37 g3) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg36at30 : Universal (edge g36) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g36))).get ([a12] : List (PortOrder.Rule (edge g36))).get 30 15 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g36) 30 :=
  LeafCertificates.relabel g36 g36 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg36at30) (by decide)

def g38 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g39 : Edges 13 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (10,8), (11,10), (12,10)]

def g40 : Edges 9 := [(1,0), (1,2), (1,3), (4,5), (6,4), (7,6), (8,6)]

theorem boundg40 : Universal (edge g40) 10 :=
  LeafCertificates.relabel g40 PortBatch.g341 ([4, 3, 5, 6, 1, 2, 0, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg341) (by decide)

theorem boundg39 : Universal (edge g39) 14 :=
  combine_pieces g39 g6 g40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg6) (by exact @boundg40) (by decide) (by decide)

noncomputable def a13roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g38) :=
  PortOrder.labelled g38 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g3 g9 g39 g3) (PortOrder.four_bounds g3 g9 g39 g3 (by exact @boundg3) (by exact @boundg9) (by exact @boundg39) (by exact @boundg3))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g38.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g9 g39 g3) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg38at32 : Universal (edge g38) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g38))).get ([a13] : List (PortOrder.Rule (edge g38))).get 32 16 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g38) 32 :=
  LeafCertificates.relabel g38 g38 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg38at32) (by decide)

def g41 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g42 : Edges 14 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g43 : Edges 10 := [(1,0), (1,2), (1,3), (4,5), (4,6), (7,4), (8,7), (9,7)]

theorem boundg43 : Universal (edge g43) 12 :=
  LeafCertificates.relabel g43 g11 ([0, 1, 2, 3, 7, 8, 9, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg11) (by decide)

theorem boundg42 : Universal (edge g42) 16 :=
  combine_pieces g42 g6 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg6) (by exact @boundg43) (by decide) (by decide)

noncomputable def a14roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a14 : PortOrder.Rule (edge g41) :=
  PortOrder.labelled g41 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g3 g9 g42 g3) (PortOrder.four_bounds g3 g9 g42 g3 (by exact @boundg3) (by exact @boundg9) (by exact @boundg42) (by exact @boundg3))
    a14roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g41.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g9 g42 g3) p)) (a14roles e.1) (a14roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg41at34 : Universal (edge g41) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g41))).get ([a14] : List (PortOrder.Rule (edge g41))).get 34 17 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g41) 34 :=
  LeafCertificates.relabel g41 g41 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg41at34) (by decide)

def g44 : Edges 19 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g45 : Edges 15 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (8,10), (8,11), (12,8), (13,12), (14,12)]

def g46 : Edges 8 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7)]

theorem boundg46 : Universal (edge g46) 10 :=
  LeafCertificates.relabel g46 PureSites.g1989 ([4, 5, 6, 7, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg1989) (by decide)

theorem boundg45 : Universal (edge g45) 17 :=
  combine_pieces g45 g14 g46 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg14) (by exact @boundg46) (by decide) (by decide)

noncomputable def a15roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a15 : PortOrder.Rule (edge g44) :=
  PortOrder.labelled g44 (PortOrder.four 0 2 15 0) (PortOrder.four 0 2 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g3 g9 g45 g3) (PortOrder.four_bounds g3 g9 g45 g3 (by exact @boundg3) (by exact @boundg9) (by exact @boundg45) (by exact @boundg3))
    a15roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g44.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g9 g45 g3) p)) (a15roles e.1) (a15roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg44at36 : Universal (edge g44) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g44))).get ([a15] : List (PortOrder.Rule (edge g44))).get 36 18 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g44) 36 :=
  LeafCertificates.relabel g44 g44 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg44at36) (by decide)

def g47 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (13,12), (13,14), (13,15)]

def g48 : Edges 12 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (9,10), (9,11)]

theorem boundg48 : Universal (edge g48) 14 :=
  LeafCertificates.relabel g48 g20 ([8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg20) (by decide)

noncomputable def a16roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a16 : PortOrder.Rule (edge g47) :=
  PortOrder.labelled g47 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g3 g9 g48 g3) (PortOrder.four_bounds g3 g9 g48 g3 (by exact @boundg3) (by exact @boundg9) (by exact @boundg48) (by exact @boundg3))
    a16roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g47.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g9 g48 g3) p)) (a16roles e.1) (a16roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg47at30 : Universal (edge g47) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g47))).get ([a16] : List (PortOrder.Rule (edge g47))).get 30 15 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g47) 30 :=
  LeafCertificates.relabel g47 g47 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg47at30) (by decide)

def g49 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g50 : Edges 13 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (10,8), (10,11), (10,12)]

def g51 : Edges 9 := [(1,0), (1,2), (1,3), (4,5), (6,4), (6,7), (6,8)]

theorem boundg51 : Universal (edge g51) 11 :=
  LeafCertificates.relabel g51 NearLeaf.g131 ([4, 5, 6, 7, 0, 8, 1, 2, 3]).get false (by decide) (by decide) (by exact @NearLeaf.boundg131) (by decide)

theorem boundg50 : Universal (edge g50) 15 :=
  combine_pieces g50 g6 g51 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg6) (by exact @boundg51) (by decide) (by decide)

noncomputable def a17roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a17 : PortOrder.Rule (edge g49) :=
  PortOrder.labelled g49 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g3 g9 g50 g3) (PortOrder.four_bounds g3 g9 g50 g3 (by exact @boundg3) (by exact @boundg9) (by exact @boundg50) (by exact @boundg3))
    a17roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g49.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g9 g50 g3) p)) (a17roles e.1) (a17roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg49at32 : Universal (edge g49) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g49))).get ([a17] : List (PortOrder.Rule (edge g49))).get 32 16 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g49) 32 :=
  LeafCertificates.relabel g49 g49 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg49at32) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow23
