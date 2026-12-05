import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer06x02
import Sumner_PortCases12
import Sumner_PortCases15
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer06x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow19
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (13,12), (14,13), (15,13)]

def roottargetg0at30 : Rooting (rev (edge g0)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 6, 0, 9, 10, 0, 12, 13, 13]).get,([0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 3, 1, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem targetg0at30 : Universal (edge g0) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g0) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg0at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case0 : Universal (edge g0) 30 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg0at30) (by decide)

def g1 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (12,13), (14,12), (15,14), (16,14)]

def roottargetg1at32 : Rooting (rev (edge g1)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 6, 0, 9, 10, 0, 12, 12, 14, 14]).get,([0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 3, 1, 2, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem targetg1at32 : Universal (edge g1) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g1) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg1at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case1 : Universal (edge g1) 32 :=
  LeafCertificates.relabel g1 g1 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg1at32) (by decide)

def g2 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g3 : Edges 0 := []

def g4 : Edges 2 := [(1,0)]

def g5 : Edges 14 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (8,10), (11,8), (12,11), (13,11)]

theorem boundg3 : Universal (edge g3) 0 :=
  LeafCertificates.relabel g3 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg4 : Universal (edge g4) 2 :=
  LeafCertificates.relabel g4 DeferredCases.g3 ([1, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

def g6 : Edges 4 := [(0,1), (2,1), (3,1)]

def g7 : Edges 10 := [(0,1), (2,1), (3,1), (4,5), (4,6), (7,4), (8,7), (9,7)]

theorem boundg6 : Universal (edge g6) 6 :=
  LeafCertificates.relabel g6 DeferredCases.g6 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

def g8 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg8 : Universal (edge g8) 8 :=
  LeafCertificates.relabel g8 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg7 : Universal (edge g7) 12 :=
  combine_pieces g7 g6 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg6) (by exact @boundg8) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 16 :=
  combine_pieces g5 g6 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g2) :=
  PortOrder.labelled g2 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g3 g4 g5 g3) (PortOrder.four_bounds g3 g4 g5 g3 (by exact @boundg3) (by exact @boundg4) (by exact @boundg5) (by exact @boundg3))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g4 g5 g3) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg2at34 : Universal (edge g2) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2))).get ([a0] : List (PortOrder.Rule (edge g2))).get 34 17 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g2) 34 :=
  LeafCertificates.relabel g2 g2 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg2at34) (by decide)

def g9 : Edges 19 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g10 : Edges 15 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (8,10), (8,11), (12,8), (13,12), (14,12)]

def g11 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

def g12 : Edges 8 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5)]

theorem boundg11 : Universal (edge g11) 10 :=
  LeafCertificates.relabel g11 PortBatch.g843 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg12 : Universal (edge g12) 10 :=
  LeafCertificates.relabel g12 NearLeaf.g11 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @NearLeaf.boundg11) (by decide)

theorem boundg10 : Universal (edge g10) 17 :=
  combine_pieces g10 g11 g12 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg11) (by exact @boundg12) (by decide) (by decide)

noncomputable def a1roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g9) :=
  PortOrder.labelled g9 (PortOrder.four 0 2 15 0) (PortOrder.four 0 2 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g3 g4 g10 g3) (PortOrder.four_bounds g3 g4 g10 g3 (by exact @boundg3) (by exact @boundg4) (by exact @boundg10) (by exact @boundg3))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g4 g10 g3) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg9at36 : Universal (edge g9) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g9))).get ([a1] : List (PortOrder.Rule (edge g9))).get 36 18 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g9) 36 :=
  LeafCertificates.relabel g9 g9 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg9at36) (by decide)

def g13 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (13,12), (13,14), (13,15)]

def g14 : Edges 12 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (9,8), (9,10), (9,11)]

theorem boundg14 : Universal (edge g14) 14 :=
  LeafCertificates.relabel g14 SingleBranchCases.c499c02101933df31 ([2, 1, 3, 4, 6, 5, 7, 8, 0, 9, 10, 11]).get false (by decide) (by decide) (by exact @SingleBranchCases.cb2126c31513eb970) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g13) :=
  PortOrder.labelled g13 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g3 g4 g14 g3) (PortOrder.four_bounds g3 g4 g14 g3 (by exact @boundg3) (by exact @boundg4) (by exact @boundg14) (by exact @boundg3))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g4 g14 g3) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg13at30 : Universal (edge g13) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g13))).get ([a2] : List (PortOrder.Rule (edge g13))).get 30 15 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g13) 30 :=
  LeafCertificates.relabel g13 g13 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg13at30) (by decide)

def g15 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g16 : Edges 13 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (10,8), (10,11), (10,12)]

def g17 : Edges 9 := [(0,1), (2,1), (3,1), (4,5), (6,4), (6,7), (6,8)]

theorem boundg17 : Universal (edge g17) 11 :=
  LeafCertificates.relabel g17 PureSites.g1363 ([5, 6, 7, 8, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1363) (by decide)

theorem boundg16 : Universal (edge g16) 15 :=
  combine_pieces g16 g6 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg6) (by exact @boundg17) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g15) :=
  PortOrder.labelled g15 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g3 g4 g16 g3) (PortOrder.four_bounds g3 g4 g16 g3 (by exact @boundg3) (by exact @boundg4) (by exact @boundg16) (by exact @boundg3))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g15.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g4 g16 g3) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg15at32 : Universal (edge g15) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g15))).get ([a3] : List (PortOrder.Rule (edge g15))).get 32 16 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g15) 32 :=
  LeafCertificates.relabel g15 g15 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg15at32) (by decide)

def g18 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g19 : Edges 14 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g20 : Edges 10 := [(0,1), (2,1), (3,1), (4,5), (4,6), (7,4), (7,8), (7,9)]

def g21 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg21 : Universal (edge g21) 8 :=
  LeafCertificates.relabel g21 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg20 : Universal (edge g20) 12 :=
  combine_pieces g20 g6 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg6) (by exact @boundg21) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 16 :=
  combine_pieces g19 g6 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg6) (by exact @boundg20) (by decide) (by decide)

noncomputable def a4roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g18) :=
  PortOrder.labelled g18 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g3 g4 g19 g3) (PortOrder.four_bounds g3 g4 g19 g3 (by exact @boundg3) (by exact @boundg4) (by exact @boundg19) (by exact @boundg3))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g18.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g4 g19 g3) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg18at34 : Universal (edge g18) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g18))).get ([a4] : List (PortOrder.Rule (edge g18))).get 34 17 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g18) 34 :=
  LeafCertificates.relabel g18 g18 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg18at34) (by decide)

def g22 : Edges 19 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g23 : Edges 15 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (8,10), (8,11), (12,8), (12,13), (12,14)]

def g24 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

theorem boundg24 : Universal (edge g24) 10 :=
  LeafCertificates.relabel g24 PendantCases.g648 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg23 : Universal (edge g23) 17 :=
  combine_pieces g23 g24 g12 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg24) (by exact @boundg12) (by decide) (by decide)

noncomputable def a5roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g22) :=
  PortOrder.labelled g22 (PortOrder.four 0 2 15 0) (PortOrder.four 0 2 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g3 g4 g23 g3) (PortOrder.four_bounds g3 g4 g23 g3 (by exact @boundg3) (by exact @boundg4) (by exact @boundg23) (by exact @boundg3))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g22.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g4 g23 g3) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg22at36 : Universal (edge g22) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g22))).get ([a5] : List (PortOrder.Rule (edge g22))).get 36 18 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g22) 36 :=
  LeafCertificates.relabel g22 g22 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg22at36) (by decide)

def g25 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (13,12), (14,13), (15,13)]

def roottargetg25at30 : Rooting (rev (edge g25)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 6, 0, 9, 10, 0, 12, 13, 13]).get,([0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 3, 1, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem targetg25at30 : Universal (edge g25) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g25) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg25at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case8 : Universal (edge g25) 30 :=
  LeafCertificates.relabel g25 g25 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg25at30) (by decide)

def g26 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def roottargetg26at32 : Rooting (rev (edge g26)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 6, 0, 9, 10, 0, 12, 12, 14, 14]).get,([0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 3, 1, 2, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem targetg26at32 : Universal (edge g26) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g26) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg26at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case9 : Universal (edge g26) 32 :=
  LeafCertificates.relabel g26 g26 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg26at32) (by decide)

def g27 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g28 : Edges 3 := [(1,0), (2,0)]

def g29 : Edges 13 := [(0,1), (2,1), (3,1), (5,4), (5,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg28 : Universal (edge g28) 4 :=
  LeafCertificates.relabel g28 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

def g30 : Edges 9 := [(1,0), (1,2), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g31 : Edges 3 := [(1,0), (1,2)]

theorem boundg31 : Universal (edge g31) 4 :=
  LeafCertificates.relabel g31 g28 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg28) (by decide)

theorem boundg30 : Universal (edge g30) 10 :=
  combine_pieces g30 g8 g31 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg8) (by exact @boundg31) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 14 :=
  combine_pieces g29 g6 g30 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg6) (by exact @boundg30) (by decide) (by decide)

noncomputable def a6roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g27) :=
  PortOrder.labelled g27 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests g3 g28 g29 g3) (PortOrder.four_bounds g3 g28 g29 g3 (by exact @boundg3) (by exact @boundg28) (by exact @boundg29) (by exact @boundg3))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g27.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g28 g29 g3) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g32 : Edges 2 := [(0,1)]

theorem boundg32 : Universal (edge g32) 2 :=
  LeafCertificates.relabel g32 g4 ([1, 0]).get false (by decide) (by decide) (by exact @boundg4) (by decide)

noncomputable def a7roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g27) :=
  PortOrder.labelled g27 (PortOrder.four 2 0 14 0) (PortOrder.four 2 0 16 0) (PortOrder.four 16 0 16 0)
    (PortOrder.forests g32 g3 g5 g3) (PortOrder.four_bounds g32 g3 g5 g3 (by exact @boundg32) (by exact @boundg3) (by exact @boundg5) (by exact @boundg3))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g27.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g32 g3 g5 g3) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg27at34 : Universal (edge g27) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g27))).get ([a6, a7] : List (PortOrder.Rule (edge g27))).get 34 17 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g27) 34 :=
  LeafCertificates.relabel g27 g27 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg27at34) (by decide)

def g33 : Edges 19 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g34 : Edges 14 := [(0,1), (2,1), (3,1), (5,4), (5,6), (7,8), (7,9), (7,10), (11,7), (12,11), (13,11)]

def g35 : Edges 7 := [(0,1), (2,1), (3,1), (5,4), (5,6)]

theorem boundg35 : Universal (edge g35) 8 :=
  LeafCertificates.relabel g35 PortBatch.g652 ([0, 1, 2, 3, 5, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem boundg34 : Universal (edge g34) 15 :=
  combine_pieces g34 g11 g35 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg11) (by exact @boundg35) (by decide) (by decide)

noncomputable def a8roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g33) :=
  PortOrder.labelled g33 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests g3 g28 g34 g3) (PortOrder.four_bounds g3 g28 g34 g3 (by exact @boundg3) (by exact @boundg28) (by exact @boundg34) (by exact @boundg3))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g33.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g28 g34 g3) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a9roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g33) :=
  PortOrder.labelled g33 (PortOrder.four 2 0 15 0) (PortOrder.four 2 0 17 0) (PortOrder.four 17 0 17 0)
    (PortOrder.forests g32 g3 g10 g3) (PortOrder.four_bounds g32 g3 g10 g3 (by exact @boundg32) (by exact @boundg3) (by exact @boundg10) (by exact @boundg3))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g33.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g32 g3 g10 g3) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg33at36 : Universal (edge g33) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g33))).get ([a8, a9] : List (PortOrder.Rule (edge g33))).get 36 18 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g33) 36 :=
  LeafCertificates.relabel g33 g33 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg33at36) (by decide)

def g36 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (13,12), (13,14), (13,15)]

def g37 : Edges 11 := [(0,1), (2,1), (3,1), (5,4), (5,6), (8,7), (8,9), (8,10)]

theorem boundg37 : Universal (edge g37) 12 :=
  LeafCertificates.relabel g37 SingleBranchCases.c78d47a8e9917fd50 ([2, 1, 3, 4, 0, 9, 10, 6, 5, 7, 8]).get true (by decide) (by decide) (by exact @SingleBranchCases.caed3f8a6bd319c76) (by decide)

noncomputable def a10roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g36) :=
  PortOrder.labelled g36 (PortOrder.four 0 3 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g3 g28 g37 g3) (PortOrder.four_bounds g3 g28 g37 g3 (by exact @boundg3) (by exact @boundg28) (by exact @boundg37) (by exact @boundg3))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g36.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g28 g37 g3) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a11roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g36) :=
  PortOrder.labelled g36 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g32 g3 g14 g3) (PortOrder.four_bounds g32 g3 g14 g3 (by exact @boundg32) (by exact @boundg3) (by exact @boundg14) (by exact @boundg3))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g36.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g32 g3 g14 g3) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg36at30 : Universal (edge g36) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g36))).get ([a10, a11] : List (PortOrder.Rule (edge g36))).get 30 15 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g36) 30 :=
  LeafCertificates.relabel g36 g36 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg36at30) (by decide)

def g38 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g39 : Edges 12 := [(0,1), (2,1), (3,1), (5,4), (5,6), (7,8), (9,7), (9,10), (9,11)]

def g40 : Edges 8 := [(1,0), (1,2), (3,4), (5,3), (5,6), (5,7)]

theorem boundg40 : Universal (edge g40) 9 :=
  LeafCertificates.relabel g40 PureSites.g1500 ([0, 1, 2, 5, 6, 4, 3, 7]).get true (by decide) (by decide) (by exact @PureSites.boundg1500) (by decide)

theorem boundg39 : Universal (edge g39) 13 :=
  combine_pieces g39 g6 g40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg6) (by exact @boundg40) (by decide) (by decide)

noncomputable def a12roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g38) :=
  PortOrder.labelled g38 (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g3 g28 g39 g3) (PortOrder.four_bounds g3 g28 g39 g3 (by exact @boundg3) (by exact @boundg28) (by exact @boundg39) (by exact @boundg3))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g38.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g28 g39 g3) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a13roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g38) :=
  PortOrder.labelled g38 (PortOrder.four 2 0 13 0) (PortOrder.four 2 0 15 0) (PortOrder.four 15 0 15 0)
    (PortOrder.forests g32 g3 g16 g3) (PortOrder.four_bounds g32 g3 g16 g3 (by exact @boundg32) (by exact @boundg3) (by exact @boundg16) (by exact @boundg3))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g38.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g32 g3 g16 g3) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg38at32 : Universal (edge g38) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g38))).get ([a12, a13] : List (PortOrder.Rule (edge g38))).get 32 16 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g38) 32 :=
  LeafCertificates.relabel g38 g38 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg38at32) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow19
