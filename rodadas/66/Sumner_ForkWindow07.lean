import Sumner_EqualScore
import Sumner_PendantPiecesLayer06x02
import Sumner_PortCases04
import Sumner_PortCases07
import Sumner_PortCases12
import Sumner_PortCases15
import Sumner_PureSitesLayer05x02
import Sumner_PureSitesLayer06x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow07
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (13,12), (14,13), (15,13)]

def g1 : Edges 0 := []

def g2 : Edges 3 := []

def g3 : Edges 11 := [(1,2), (1,3), (4,0), (4,5), (4,6), (8,7), (9,8), (10,8)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 3 :=
  LeafCertificates.relabel g2 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

def g4 : Edges 4 := [(1,0), (1,2), (1,3)]

def g5 : Edges 7 := [(0,1), (0,2), (4,3), (5,4), (6,4)]

theorem boundg4 : Universal (edge g4) 6 :=
  LeafCertificates.relabel g4 DeferredCases.g6 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg5 : Universal (edge g5) 8 :=
  LeafCertificates.relabel g5 PortBatch.g391 ([0, 5, 6, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg391) (by decide)

theorem boundg3 : Universal (edge g3) 12 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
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

def g6 : Edges 17 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g7 : Edges 12 := [(1,2), (1,3), (4,0), (4,5), (4,6), (7,8), (9,7), (10,9), (11,9)]

def g8 : Edges 8 := [(0,1), (0,2), (3,4), (5,3), (6,5), (7,5)]

def g9 : Edges 3 := [(0,1), (0,2)]

def g10 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg9 : Universal (edge g9) 4 :=
  LeafCertificates.relabel g9 DeferredCases.g49 ([0, 1, 2]).get true (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg10 : Universal (edge g10) 6 :=
  LeafCertificates.relabel g10 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg8 : Universal (edge g8) 9 :=
  combine_pieces g8 g9 g10 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 6 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 13 :=
  combine_pieces g7 g4 g8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg4) (by exact @boundg8) (by decide) (by decide)

noncomputable def a1roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g6) :=
  PortOrder.labelled g6 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g2 g7 g1) (PortOrder.four_bounds g1 g2 g7 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg7) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g7 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg6at32 : Universal (edge g6) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g6))).get ([a1] : List (PortOrder.Rule (edge g6))).get 32 16 (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g6) 32 :=
  LeafCertificates.relabel g6 g6 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg6at32) (by decide)

def g11 : Edges 18 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g12 : Edges 13 := [(1,2), (1,3), (4,0), (4,5), (4,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g13 : Edges 9 := [(0,1), (0,2), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g14 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg14 : Universal (edge g14) 8 :=
  LeafCertificates.relabel g14 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg13 : Universal (edge g13) 10 :=
  combine_pieces g13 g14 g9 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg14) (by exact @boundg9) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 14 :=
  combine_pieces g12 g4 g13 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg4) (by exact @boundg13) (by decide) (by decide)

noncomputable def a2roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g11) :=
  PortOrder.labelled g11 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g2 g12 g1) (PortOrder.four_bounds g1 g2 g12 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg12) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g11.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g12 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg11at34 : Universal (edge g11) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g11))).get ([a2] : List (PortOrder.Rule (edge g11))).get 34 17 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g11) 34 :=
  LeafCertificates.relabel g11 g11 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg11at34) (by decide)

def g15 : Edges 19 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g16 : Edges 14 := [(1,2), (1,3), (4,0), (4,5), (4,6), (7,8), (7,9), (7,10), (11,7), (12,11), (13,11)]

def g17 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

def g18 : Edges 7 := [(1,2), (1,3), (4,0), (4,5), (4,6)]

theorem boundg17 : Universal (edge g17) 10 :=
  LeafCertificates.relabel g17 PortBatch.g843 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg18 : Universal (edge g18) 8 :=
  LeafCertificates.relabel g18 PortBatch.g655 ([1, 4, 5, 6, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg16 : Universal (edge g16) 15 :=
  combine_pieces g16 g17 g18 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg17) (by exact @boundg18) (by decide) (by decide)

noncomputable def a3roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g15) :=
  PortOrder.labelled g15 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests g1 g2 g16 g1) (PortOrder.four_bounds g1 g2 g16 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg16) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g15.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g16 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg15at36 : Universal (edge g15) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g15))).get ([a3] : List (PortOrder.Rule (edge g15))).get 36 18 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g15) 36 :=
  LeafCertificates.relabel g15 g15 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg15at36) (by decide)

def g19 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (13,12), (13,14), (13,15)]

theorem case4 : Universal (edge g19) 30 :=
  LeafCertificates.relabel g19 SingleBranchCases.c459ffd3300f72610 ([2, 1, 0, 13, 14, 15, 10, 11, 12, 3, 4, 5, 6, 7, 8, 9]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.c0a4800685ef3cbb7) (by decide)

def g20 : Edges 17 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g21 : Edges 12 := [(1,2), (1,3), (4,0), (4,5), (4,6), (7,8), (9,7), (9,10), (9,11)]

def g22 : Edges 8 := [(0,1), (0,2), (3,4), (5,3), (5,6), (5,7)]

theorem boundg22 : Universal (edge g22) 9 :=
  LeafCertificates.relabel g22 PureSites.g1500 ([1, 0, 2, 5, 6, 4, 3, 7]).get true (by decide) (by decide) (by exact @PureSites.boundg1500) (by decide)

theorem boundg21 : Universal (edge g21) 13 :=
  combine_pieces g21 g4 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg4) (by exact @boundg22) (by decide) (by decide)

noncomputable def a4roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g20) :=
  PortOrder.labelled g20 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g2 g21 g1) (PortOrder.four_bounds g1 g2 g21 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg21) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g20.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g21 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg20at32 : Universal (edge g20) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g20))).get ([a4] : List (PortOrder.Rule (edge g20))).get 32 16 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g20) 32 :=
  LeafCertificates.relabel g20 g20 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg20at32) (by decide)

def g23 : Edges 18 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g24 : Edges 13 := [(1,2), (1,3), (4,0), (4,5), (4,6), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g25 : Edges 9 := [(0,1), (0,2), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g26 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg26 : Universal (edge g26) 8 :=
  LeafCertificates.relabel g26 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg25 : Universal (edge g25) 10 :=
  combine_pieces g25 g26 g9 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg26) (by exact @boundg9) (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 14 :=
  combine_pieces g24 g4 g25 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg4) (by exact @boundg25) (by decide) (by decide)

noncomputable def a5roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g23) :=
  PortOrder.labelled g23 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g2 g24 g1) (PortOrder.four_bounds g1 g2 g24 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg24) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g23.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g24 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg23at34 : Universal (edge g23) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g23))).get ([a5] : List (PortOrder.Rule (edge g23))).get 34 17 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g23) 34 :=
  LeafCertificates.relabel g23 g23 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg23at34) (by decide)

def g27 : Edges 19 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g28 : Edges 14 := [(1,2), (1,3), (4,0), (4,5), (4,6), (7,8), (7,9), (7,10), (11,7), (11,12), (11,13)]

def g29 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

theorem boundg29 : Universal (edge g29) 10 :=
  LeafCertificates.relabel g29 PendantCases.g648 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg28 : Universal (edge g28) 15 :=
  combine_pieces g28 g29 g18 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg29) (by exact @boundg18) (by decide) (by decide)

noncomputable def a6roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g27) :=
  PortOrder.labelled g27 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests g1 g2 g28 g1) (PortOrder.four_bounds g1 g2 g28 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg28) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g27.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g28 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg27at36 : Universal (edge g27) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g27))).get ([a6] : List (PortOrder.Rule (edge g27))).get 36 18 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g27) 36 :=
  LeafCertificates.relabel g27 g27 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg27at36) (by decide)

def g30 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,0), (9,10), (9,11), (12,1), (13,12), (14,13), (15,13)]

def g31 : Edges 11 := [(2,1), (3,1), (4,0), (4,5), (4,6), (8,7), (9,8), (10,8)]

theorem boundg31 : Universal (edge g31) 12 :=
  LeafCertificates.relabel g31 SingleBranchCases.cb5e7a8cc37fe2eb0 ([3, 6, 7, 8, 2, 4, 5, 1, 0, 9, 10]).get true (by decide) (by decide) (by exact @SingleBranchCases.c226284660dbb9cbb) (by decide)

noncomputable def a7roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g30) :=
  PortOrder.labelled g30 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g2 g31 g1) (PortOrder.four_bounds g1 g2 g31 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg31) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g30.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g31 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg30at30 : Universal (edge g30) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g30))).get ([a7] : List (PortOrder.Rule (edge g30))).get 30 15 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g30) 30 :=
  LeafCertificates.relabel g30 g30 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg30at30) (by decide)

def g32 : Edges 17 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,0), (9,10), (9,11), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g33 : Edges 12 := [(2,1), (3,1), (4,0), (4,5), (4,6), (7,8), (9,7), (10,9), (11,9)]

def g34 : Edges 8 := [(1,0), (2,0), (3,4), (5,3), (6,5), (7,5)]

theorem boundg34 : Universal (edge g34) 9 :=
  LeafCertificates.relabel g34 PureSites.g1637 ([6, 5, 7, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1637) (by decide)

theorem boundg33 : Universal (edge g33) 13 :=
  combine_pieces g33 g4 g34 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg4) (by exact @boundg34) (by decide) (by decide)

noncomputable def a8roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g32) :=
  PortOrder.labelled g32 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g2 g33 g1) (PortOrder.four_bounds g1 g2 g33 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg33) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g32.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g33 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg32at32 : Universal (edge g32) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g32))).get ([a8] : List (PortOrder.Rule (edge g32))).get 32 16 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g32) 32 :=
  LeafCertificates.relabel g32 g32 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg32at32) (by decide)

def g35 : Edges 18 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,0), (9,10), (9,11), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g36 : Edges 13 := [(2,1), (3,1), (4,0), (4,5), (4,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g37 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg37 : Universal (edge g37) 10 :=
  LeafCertificates.relabel g37 g13 ([0, 1, 2, 6, 7, 8, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg13) (by decide)

theorem boundg36 : Universal (edge g36) 14 :=
  combine_pieces g36 g4 g37 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg4) (by exact @boundg37) (by decide) (by decide)

noncomputable def a9roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g35) :=
  PortOrder.labelled g35 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g2 g36 g1) (PortOrder.four_bounds g1 g2 g36 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg36) (by exact @boundg1))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g35.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g36 g1) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg35at34 : Universal (edge g35) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g35))).get ([a9] : List (PortOrder.Rule (edge g35))).get 34 17 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g35) 34 :=
  LeafCertificates.relabel g35 g35 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg35at34) (by decide)

def g38 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,0), (9,10), (9,11), (12,1), (13,12), (13,14), (13,15)]

theorem case11 : Universal (edge g38) 30 :=
  LeafCertificates.relabel g38 SingleBranchCases.c199ff3b3ec9f06ff ([2, 1, 0, 13, 14, 15, 10, 11, 12, 3, 4, 5, 6, 7, 8, 9]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.c01cc5b87aab2cb81) (by decide)

def g39 : Edges 17 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,0), (9,10), (9,11), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g40 : Edges 12 := [(2,1), (3,1), (4,0), (4,5), (4,6), (7,8), (9,7), (9,10), (9,11)]

def g41 : Edges 8 := [(1,0), (2,0), (3,4), (5,3), (5,6), (5,7)]

theorem boundg41 : Universal (edge g41) 9 :=
  LeafCertificates.relabel g41 PureSites.g1557 ([6, 5, 7, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1557) (by decide)

theorem boundg40 : Universal (edge g40) 13 :=
  combine_pieces g40 g4 g41 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg4) (by exact @boundg41) (by decide) (by decide)

noncomputable def a10roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g39) :=
  PortOrder.labelled g39 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g2 g40 g1) (PortOrder.four_bounds g1 g2 g40 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg40) (by exact @boundg1))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g39.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g40 g1) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg39at32 : Universal (edge g39) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g39))).get ([a10] : List (PortOrder.Rule (edge g39))).get 32 16 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g39) 32 :=
  LeafCertificates.relabel g39 g39 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg39at32) (by decide)

def g42 : Edges 18 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,0), (9,10), (9,11), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g43 : Edges 13 := [(2,1), (3,1), (4,0), (4,5), (4,6), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g44 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g45 : Edges 3 := [(1,0), (2,0)]

theorem boundg45 : Universal (edge g45) 4 :=
  LeafCertificates.relabel g45 g9 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg9) (by decide)

theorem boundg44 : Universal (edge g44) 10 :=
  combine_pieces g44 g26 g45 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg26) (by exact @boundg45) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 14 :=
  combine_pieces g43 g4 g44 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg4) (by exact @boundg44) (by decide) (by decide)

noncomputable def a11roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g42) :=
  PortOrder.labelled g42 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g2 g43 g1) (PortOrder.four_bounds g1 g2 g43 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg43) (by exact @boundg1))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g42.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g43 g1) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg42at34 : Universal (edge g42) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g42))).get ([a11] : List (PortOrder.Rule (edge g42))).get 34 17 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g42) 34 :=
  LeafCertificates.relabel g42 g42 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg42at34) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow07
