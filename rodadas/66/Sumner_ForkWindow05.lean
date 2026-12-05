import Sumner_EqualScore
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren27
import Sumner_PortCases04
import Sumner_PortCases12
import Sumner_PortCases15
import Sumner_PureSitesLayer05x02
import Sumner_PureSitesLayer06x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow05
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 17 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,0), (10,11), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g1 : Edges 0 := []

def g2 : Edges 3 := []

def g3 : Edges 12 := [(2,1), (3,1), (4,1), (5,0), (5,6), (7,8), (9,7), (9,10), (9,11)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 3 :=
  LeafCertificates.relabel g2 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

def g4 : Edges 4 := [(1,0), (2,0), (3,0)]

def g5 : Edges 8 := [(1,0), (1,2), (3,4), (5,3), (5,6), (5,7)]

theorem boundg4 : Universal (edge g4) 6 :=
  LeafCertificates.relabel g4 DeferredCases.g6 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg5 : Universal (edge g5) 9 :=
  LeafCertificates.relabel g5 PureSites.g1500 ([0, 1, 2, 5, 6, 4, 3, 7]).get true (by decide) (by decide) (by exact @PureSites.boundg1500) (by decide)

theorem boundg3 : Universal (edge g3) 13 :=
  combine_pieces g3 g4 g5 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g2 g3 g1) (PortOrder.four_bounds g1 g2 g3 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg3) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g3 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg0at32 : Universal (edge g0) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g0))).get ([a0] : List (PortOrder.Rule (edge g0))).get 32 16 (by decide) (by decide) (by decide)

theorem case0 : Universal (edge g0) 32 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg0at32) (by decide)

def g6 : Edges 18 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,0), (10,11), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g7 : Edges 13 := [(2,1), (3,1), (4,1), (5,0), (5,6), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g8 : Edges 9 := [(1,0), (1,2), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g9 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

def g10 : Edges 3 := [(1,0), (1,2)]

theorem boundg9 : Universal (edge g9) 8 :=
  LeafCertificates.relabel g9 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg10 : Universal (edge g10) 4 :=
  LeafCertificates.relabel g10 DeferredCases.g49 ([1, 0, 2]).get true (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg8 : Universal (edge g8) 10 :=
  combine_pieces g8 g9 g10 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 14 :=
  combine_pieces g7 g4 g8 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg4) (by exact @boundg8) (by decide) (by decide)

noncomputable def a1roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g6) :=
  PortOrder.labelled g6 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g2 g7 g1) (PortOrder.four_bounds g1 g2 g7 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg7) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g7 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg6at34 : Universal (edge g6) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g6))).get ([a1] : List (PortOrder.Rule (edge g6))).get 34 17 (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g6) 34 :=
  LeafCertificates.relabel g6 g6 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg6at34) (by decide)

def g11 : Edges 16 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (13,12), (14,13), (15,13)]

def g12 : Edges 11 := [(0,4), (1,2), (1,3), (5,4), (6,4), (8,7), (9,8), (10,8)]

theorem boundg12 : Universal (edge g12) 12 :=
  LeafCertificates.relabel g12 SingleBranchCases.c8421b4c4b5211b41 ([4, 7, 8, 9, 3, 5, 6, 10, 0, 1, 2]).get false (by decide) (by decide) (by exact @SingleBranchCases.c0bd319d588d8c0bf) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g11) :=
  PortOrder.labelled g11 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g2 g12 g1) (PortOrder.four_bounds g1 g2 g12 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg12) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g11.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g12 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg11at30 : Universal (edge g11) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g11))).get ([a2] : List (PortOrder.Rule (edge g11))).get 30 15 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g11) 30 :=
  LeafCertificates.relabel g11 g11 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg11at30) (by decide)

def g13 : Edges 17 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g14 : Edges 12 := [(0,4), (1,2), (1,3), (5,4), (6,4), (7,8), (9,7), (10,9), (11,9)]

def g15 : Edges 4 := [(0,1), (2,1), (3,1)]

def g16 : Edges 8 := [(0,1), (0,2), (3,4), (5,3), (6,5), (7,5)]

theorem boundg15 : Universal (edge g15) 6 :=
  LeafCertificates.relabel g15 g4 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg4) (by decide)

def g17 : Edges 3 := [(0,1), (0,2)]

def g18 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg17 : Universal (edge g17) 4 :=
  LeafCertificates.relabel g17 g10 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg10) (by decide)

theorem boundg18 : Universal (edge g18) 6 :=
  LeafCertificates.relabel g18 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg16 : Universal (edge g16) 9 :=
  combine_pieces g16 g17 g18 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 6 (by exact @boundg17) (by exact @boundg18) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 13 :=
  combine_pieces g14 g15 g16 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg15) (by exact @boundg16) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g13) :=
  PortOrder.labelled g13 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g2 g14 g1) (PortOrder.four_bounds g1 g2 g14 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg14) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g14 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg13at32 : Universal (edge g13) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g13))).get ([a3] : List (PortOrder.Rule (edge g13))).get 32 16 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g13) 32 :=
  LeafCertificates.relabel g13 g13 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg13at32) (by decide)

def g19 : Edges 18 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g20 : Edges 13 := [(0,4), (1,2), (1,3), (5,4), (6,4), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g21 : Edges 9 := [(0,1), (0,2), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g22 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg22 : Universal (edge g22) 8 :=
  LeafCertificates.relabel g22 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg21 : Universal (edge g21) 10 :=
  combine_pieces g21 g22 g17 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg22) (by exact @boundg17) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 14 :=
  combine_pieces g20 g15 g21 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg15) (by exact @boundg21) (by decide) (by decide)

noncomputable def a4roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g19) :=
  PortOrder.labelled g19 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g2 g20 g1) (PortOrder.four_bounds g1 g2 g20 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg20) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g19.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g20 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg19at34 : Universal (edge g19) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g19))).get ([a4] : List (PortOrder.Rule (edge g19))).get 34 17 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g19) 34 :=
  LeafCertificates.relabel g19 g19 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg19at34) (by decide)

def g23 : Edges 19 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g24 : Edges 14 := [(0,4), (1,2), (1,3), (5,4), (6,4), (7,8), (7,9), (7,10), (11,7), (12,11), (13,11)]

def g25 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

def g26 : Edges 7 := [(0,4), (1,2), (1,3), (5,4), (6,4)]

theorem boundg25 : Universal (edge g25) 10 :=
  LeafCertificates.relabel g25 PortBatch.g843 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg26 : Universal (edge g26) 8 :=
  LeafCertificates.relabel g26 PortBatch.g652 ([0, 4, 5, 6, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem boundg24 : Universal (edge g24) 15 :=
  combine_pieces g24 g25 g26 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg25) (by exact @boundg26) (by decide) (by decide)

noncomputable def a5roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g23) :=
  PortOrder.labelled g23 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests g1 g2 g24 g1) (PortOrder.four_bounds g1 g2 g24 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg24) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g23.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g24 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg23at36 : Universal (edge g23) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g23))).get ([a5] : List (PortOrder.Rule (edge g23))).get 36 18 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g23) 36 :=
  LeafCertificates.relabel g23 g23 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg23at36) (by decide)

def g27 : Edges 16 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (13,12), (13,14), (13,15)]

theorem case6 : Universal (edge g27) 30 :=
  LeafCertificates.relabel g27 SingleBranchCases.c8d288f18fc75a239 ([2, 1, 0, 13, 14, 15, 10, 11, 12, 3, 4, 5, 6, 7, 8, 9]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.cdd6b1a44f2a48a17) (by decide)

def g28 : Edges 17 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g29 : Edges 12 := [(0,4), (1,2), (1,3), (5,4), (6,4), (7,8), (9,7), (9,10), (9,11)]

theorem boundg29 : Universal (edge g29) 13 :=
  LeafCertificates.relabel g29 g3 ([2, 5, 0, 6, 1, 3, 4, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg3) (by decide)

noncomputable def a6roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g28) :=
  PortOrder.labelled g28 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g2 g29 g1) (PortOrder.four_bounds g1 g2 g29 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg29) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g28.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g29 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg28at32 : Universal (edge g28) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g28))).get ([a6] : List (PortOrder.Rule (edge g28))).get 32 16 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g28) 32 :=
  LeafCertificates.relabel g28 g28 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg28at32) (by decide)

def g30 : Edges 18 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g31 : Edges 13 := [(0,4), (1,2), (1,3), (5,4), (6,4), (7,8), (7,9), (10,7), (10,11), (10,12)]

theorem boundg31 : Universal (edge g31) 14 :=
  LeafCertificates.relabel g31 g7 ([2, 5, 0, 6, 1, 3, 4, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg7) (by decide)

noncomputable def a7roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g30) :=
  PortOrder.labelled g30 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g2 g31 g1) (PortOrder.four_bounds g1 g2 g31 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg31) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g30.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g31 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg30at34 : Universal (edge g30) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g30))).get ([a7] : List (PortOrder.Rule (edge g30))).get 34 17 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g30) 34 :=
  LeafCertificates.relabel g30 g30 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg30at34) (by decide)

def g32 : Edges 19 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g33 : Edges 14 := [(0,4), (1,2), (1,3), (5,4), (6,4), (7,8), (7,9), (7,10), (11,7), (11,12), (11,13)]

def g34 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

theorem boundg34 : Universal (edge g34) 10 :=
  LeafCertificates.relabel g34 PendantCases.g648 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg33 : Universal (edge g33) 15 :=
  combine_pieces g33 g34 g26 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg34) (by exact @boundg26) (by decide) (by decide)

noncomputable def a8roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g32) :=
  PortOrder.labelled g32 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests g1 g2 g33 g1) (PortOrder.four_bounds g1 g2 g33 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg33) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g32.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g33 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg32at36 : Universal (edge g32) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g32))).get ([a8] : List (PortOrder.Rule (edge g32))).get 36 18 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g32) 36 :=
  LeafCertificates.relabel g32 g32 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg32at36) (by decide)

def g35 : Edges 16 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (13,12), (14,13), (15,13)]

def g36 : Edges 11 := [(0,4), (2,1), (3,1), (5,4), (6,4), (8,7), (9,8), (10,8)]

def g37 : Edges 7 := [(1,0), (2,0), (4,3), (5,4), (6,4)]

theorem boundg37 : Universal (edge g37) 8 :=
  LeafCertificates.relabel g37 PilotChildren.g1040 ([5, 0, 6, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PilotChildren.boundg1040) (by decide)

theorem boundg36 : Universal (edge g36) 12 :=
  combine_pieces g36 g15 g37 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg15) (by exact @boundg37) (by decide) (by decide)

noncomputable def a9roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g35) :=
  PortOrder.labelled g35 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g2 g36 g1) (PortOrder.four_bounds g1 g2 g36 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg36) (by exact @boundg1))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g35.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g36 g1) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg35at30 : Universal (edge g35) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g35))).get ([a9] : List (PortOrder.Rule (edge g35))).get 30 15 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g35) 30 :=
  LeafCertificates.relabel g35 g35 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg35at30) (by decide)

def g38 : Edges 17 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g39 : Edges 12 := [(0,4), (2,1), (3,1), (5,4), (6,4), (7,8), (9,7), (10,9), (11,9)]

def g40 : Edges 8 := [(1,0), (2,0), (3,4), (5,3), (6,5), (7,5)]

theorem boundg40 : Universal (edge g40) 9 :=
  LeafCertificates.relabel g40 PureSites.g1637 ([6, 5, 7, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1637) (by decide)

theorem boundg39 : Universal (edge g39) 13 :=
  combine_pieces g39 g15 g40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg15) (by exact @boundg40) (by decide) (by decide)

noncomputable def a10roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g38) :=
  PortOrder.labelled g38 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g2 g39 g1) (PortOrder.four_bounds g1 g2 g39 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg39) (by exact @boundg1))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g38.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g39 g1) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg38at32 : Universal (edge g38) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g38))).get ([a10] : List (PortOrder.Rule (edge g38))).get 32 16 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g38) 32 :=
  LeafCertificates.relabel g38 g38 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg38at32) (by decide)

def g41 : Edges 18 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g42 : Edges 13 := [(0,4), (2,1), (3,1), (5,4), (6,4), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g43 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg43 : Universal (edge g43) 10 :=
  LeafCertificates.relabel g43 g21 ([0, 1, 2, 6, 7, 8, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg21) (by decide)

theorem boundg42 : Universal (edge g42) 14 :=
  combine_pieces g42 g15 g43 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg15) (by exact @boundg43) (by decide) (by decide)

noncomputable def a11roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g41) :=
  PortOrder.labelled g41 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g2 g42 g1) (PortOrder.four_bounds g1 g2 g42 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg42) (by exact @boundg1))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g41.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g42 g1) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg41at34 : Universal (edge g41) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g41))).get ([a11] : List (PortOrder.Rule (edge g41))).get 34 17 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g41) 34 :=
  LeafCertificates.relabel g41 g41 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg41at34) (by decide)

def g44 : Edges 16 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (13,12), (13,14), (13,15)]

theorem case13 : Universal (edge g44) 30 :=
  LeafCertificates.relabel g44 SingleBranchCases.c29a573e1dff8b442 ([2, 1, 0, 13, 14, 15, 10, 11, 12, 3, 4, 5, 6, 7, 8, 9]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.c949291c90a077a6d) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow05
