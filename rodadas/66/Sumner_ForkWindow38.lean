import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer03x03
import Sumner_PilotChildren23
import Sumner_PortCases01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow38
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (7,8), (7,9), (7,10), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g1 : Edges 0 := []

def g2 : Edges 3 := []

def g3 : Edges 13 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 3 :=
  LeafCertificates.relabel g2 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

def g4 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,5), (7,5)]

def g5 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]

def g6 : Edges 3 := [(1,0), (2,0)]

def g7 : Edges 4 := [(0,1)]

theorem boundg6 : Universal (edge g6) 4 :=
  LeafCertificates.relabel g6 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg7 : Universal (edge g7) 4 :=
  LeafCertificates.relabel g7 DeferredCases.g81 ([3, 1, 0, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg81) (by decide)

def g4p2 : Rule (edge g4) :=
  labelled_rule g4 g6 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g8 : Edges 2 := []

def g9 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg8 : Universal (edge g8) 2 :=
  LeafCertificates.relabel g8 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg9 : Universal (edge g9) 8 :=
  LeafCertificates.relabel g9 NearLeaf.g16 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

def g4p5 : Rule (edge g4) :=
  labelled_rule g4 g8 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 12 :=
  by_window ([g4p2, g4p5] : List (Rule (edge g4))).get 12 2 4 (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 8 :=
  LeafCertificates.relabel g5 DeferredCases.g20 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @DeferredCases.boundg20) (by decide)

theorem boundg3 : Universal (edge g3) 16 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 16 16 0)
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

def g10 : Edges 19 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (7,8), (7,9), (7,10), (12,11), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g11 : Edges 14 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,7), (12,11), (13,11)]

def g12 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,2), (7,6), (8,6)]

def g13 : Edges 5 := [(0,1)]

theorem boundg13 : Universal (edge g13) 5 :=
  LeafCertificates.relabel g13 DeferredCases.g96 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg96) (by decide)

def g12p2 : Rule (edge g12) :=
  labelled_rule g12 g6 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg6) (by exact @boundg13) (by decide) (by decide)

def g14 : Edges 6 := [(0,1), (2,1), (2,3), (2,4), (2,5)]

theorem boundg14 : Universal (edge g14) 10 :=
  LeafCertificates.relabel g14 NearLeaf.g21 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @NearLeaf.boundg21) (by decide)

def g12p6 : Rule (edge g12) :=
  labelled_rule g12 g8 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg8) (by exact @boundg14) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 14 :=
  by_window ([g12p2, g12p6] : List (Rule (edge g12))).get 14 2 5 (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 17 :=
  combine_pieces g11 g12 g5 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 8 (by exact @boundg12) (by exact @boundg5) (by decide) (by decide)

noncomputable def a1roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g10) :=
  PortOrder.labelled g10 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g1 g2 g11 g1) (PortOrder.four_bounds g1 g2 g11 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg11) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g10.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g11 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg10at36 : Universal (edge g10) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g10))).get ([a1] : List (PortOrder.Rule (edge g10))).get 36 18 (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g10) 36 :=
  LeafCertificates.relabel g10 g10 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg10at36) (by decide)

def g15 : Edges 16 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (7,8), (7,9), (7,10), (12,11), (13,12), (13,14), (13,15)]

def g16 : Edges 11 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (8,9), (8,10)]

def g17 : Edges 6 := [(0,1), (2,1), (3,2), (3,4), (3,5)]

theorem boundg17 : Universal (edge g17) 8 :=
  LeafCertificates.relabel g17 PilotChildren.g862 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

theorem boundg16 : Universal (edge g16) 13 :=
  combine_pieces g16 g5 g17 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg5) (by exact @boundg17) (by decide) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g15) :=
  PortOrder.labelled g15 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g2 g16 g1) (PortOrder.four_bounds g1 g2 g16 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg16) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g15.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g16 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg15at30 : Universal (edge g15) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g15))).get ([a2] : List (PortOrder.Rule (edge g15))).get 30 15 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g15) 30 :=
  LeafCertificates.relabel g15 g15 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg15at30) (by decide)

def g18 : Edges 17 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (7,8), (7,9), (7,10), (12,11), (12,13), (14,12), (14,15), (14,16)]

def g19 : Edges 12 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (9,7), (9,10), (9,11)]

def g20 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (4,5), (4,6)]

def g21 : Edges 6 := [(0,1), (2,1), (2,3)]

theorem boundg21 : Universal (edge g21) 6 :=
  LeafCertificates.relabel g21 PortBatch.g15 ([5, 2, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg15) (by decide)

def g20p4 : Rule (edge g20) :=
  labelled_rule g20 g1 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg21) (by decide) (by decide)

def g22 : Edges 3 := [(0,1), (0,2)]

def g23 : Edges 3 := [(0,1)]

theorem boundg22 : Universal (edge g22) 4 :=
  LeafCertificates.relabel g22 g6 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg6) (by decide)

theorem boundg23 : Universal (edge g23) 3 :=
  LeafCertificates.relabel g23 DeferredCases.g82 ([2, 0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg82) (by decide)

def g20p2 : Rule (edge g20) :=
  labelled_rule g20 g22 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg22) (by exact @boundg23) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 10 :=
  by_window ([g20p4, g20p2] : List (Rule (edge g20))).get 10 0 3 (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 15 :=
  combine_pieces g19 g20 g5 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg20) (by exact @boundg5) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g18) :=
  PortOrder.labelled g18 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g2 g19 g1) (PortOrder.four_bounds g1 g2 g19 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg19) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g18.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g19 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg18at32 : Universal (edge g18) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g18))).get ([a3] : List (PortOrder.Rule (edge g18))).get 32 16 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g18) 32 :=
  LeafCertificates.relabel g18 g18 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg18at32) (by decide)

def g24 : Edges 18 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (7,8), (7,9), (7,10), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g25 : Edges 13 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g26 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (5,6), (5,7)]

def g26p2 : Rule (edge g26) :=
  labelled_rule g26 g22 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg22) (by exact @boundg7) (by decide) (by decide)

def g27 : Edges 7 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg27 : Universal (edge g27) 8 :=
  LeafCertificates.relabel g27 PendantCases.g889 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg889) (by decide)

def g26p5 : Rule (edge g26) :=
  labelled_rule g26 g1 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg27) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 12 :=
  by_window ([g26p2, g26p5] : List (Rule (edge g26))).get 12 0 4 (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 16 :=
  combine_pieces g25 g26 g5 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg26) (by exact @boundg5) (by decide) (by decide)

noncomputable def a4roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g24) :=
  PortOrder.labelled g24 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g2 g25 g1) (PortOrder.four_bounds g1 g2 g25 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg25) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g24.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g25 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg24at34 : Universal (edge g24) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g24))).get ([a4] : List (PortOrder.Rule (edge g24))).get 34 17 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g24) 34 :=
  LeafCertificates.relabel g24 g24 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg24at34) (by decide)

def g28 : Edges 19 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (7,8), (7,9), (7,10), (12,11), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g29 : Edges 14 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,7), (11,12), (11,13)]

def g30 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,2), (6,7), (6,8)]

def g30p2 : Rule (edge g30) :=
  labelled_rule g30 g22 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg22) (by exact @boundg13) (by decide) (by decide)

def g31 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (2,5)]

theorem boundg31 : Universal (edge g31) 10 :=
  LeafCertificates.relabel g31 SingleBranchCases.c5558f43bd6e26bd7 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @SingleBranchCases.cf733e81921d71fd7) (by decide)

def g30p6 : Rule (edge g30) :=
  labelled_rule g30 g1 g31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg31) (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 14 :=
  by_window ([g30p2, g30p6] : List (Rule (edge g30))).get 14 0 5 (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 17 :=
  combine_pieces g29 g30 g5 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 8 (by exact @boundg30) (by exact @boundg5) (by decide) (by decide)

noncomputable def a5roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g28) :=
  PortOrder.labelled g28 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g1 g2 g29 g1) (PortOrder.four_bounds g1 g2 g29 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg29) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g28.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g29 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg28at36 : Universal (edge g28) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g28))).get ([a5] : List (PortOrder.Rule (edge g28))).get 36 18 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g28) 36 :=
  LeafCertificates.relabel g28 g28 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg28at36) (by decide)

def g32 : Edges 16 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11), (12,1), (13,12), (14,13), (15,13)]

def roottargetg32at30 : Rooting (edge g32) :=
  ⟨14,([1, 12, 1, 0, 3, 4, 4, 4, 0, 8, 9, 9, 13, 14, 14, 13]).get,([4, 3, 4, 5, 6, 7, 7, 7, 5, 6, 7, 7, 2, 1, 0, 2]).get,rfl,by decide,by decide,by decide⟩

theorem targetg32at30 : Universal (edge g32) 30 := by
  intro V _ R ht size
  exact roottargetg32at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case6 : Universal (edge g32) 30 :=
  LeafCertificates.relabel g32 g32 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg32at30) (by decide)

def g33 : Edges 17 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11), (12,1), (12,13), (14,12), (15,14), (16,14)]

def roottargetg33at32 : Rooting (edge g33) :=
  ⟨15,([1, 12, 1, 0, 3, 4, 4, 4, 0, 8, 9, 9, 14, 12, 15, 15, 14]).get,([4, 3, 4, 5, 6, 7, 7, 7, 5, 6, 7, 7, 2, 3, 1, 0, 2]).get,rfl,by decide,by decide,by decide⟩

theorem targetg33at32 : Universal (edge g33) 32 := by
  intro V _ R ht size
  exact roottargetg33at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case7 : Universal (edge g33) 32 :=
  LeafCertificates.relabel g33 g33 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg33at32) (by decide)

def g34 : Edges 18 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def roottargetg34at34 : Rooting (edge g34) :=
  ⟨16,([1, 12, 1, 0, 3, 4, 4, 4, 0, 8, 9, 9, 15, 12, 12, 16, 16, 15]).get,([4, 3, 4, 5, 6, 7, 7, 7, 5, 6, 7, 7, 2, 3, 3, 1, 0, 2]).get,rfl,by decide,by decide,by decide⟩

theorem targetg34at34 : Universal (edge g34) 34 := by
  intro V _ R ht size
  exact roottargetg34at34.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case8 : Universal (edge g34) 34 :=
  LeafCertificates.relabel g34 g34 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg34at34) (by decide)

def g35 : Edges 19 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11), (12,1), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def roottargetg35at36 : Rooting (edge g35) :=
  ⟨17,([1, 12, 1, 0, 3, 4, 4, 4, 0, 8, 9, 9, 16, 12, 12, 12, 17, 17, 16]).get,([4, 3, 4, 5, 6, 7, 7, 7, 5, 6, 7, 7, 2, 3, 3, 3, 1, 0, 2]).get,rfl,by decide,by decide,by decide⟩

theorem targetg35at36 : Universal (edge g35) 36 := by
  intro V _ R ht size
  exact roottargetg35at36.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case9 : Universal (edge g35) 36 :=
  LeafCertificates.relabel g35 g35 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg35at36) (by decide)

def g36 : Edges 16 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11), (12,1), (13,12), (13,14), (13,15)]

def roottargetg36at30 : Rooting (edge g36) :=
  ⟨0,([0, 0, 1, 0, 3, 4, 4, 4, 0, 8, 9, 9, 1, 12, 13, 13]).get,([0, 1, 2, 1, 2, 3, 3, 3, 1, 2, 3, 3, 2, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg36at30 : Universal (edge g36) 30 := by
  intro V _ R ht size
  exact roottargetg36at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case10 : Universal (edge g36) 30 :=
  LeafCertificates.relabel g36 g36 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg36at30) (by decide)

def g37 : Edges 17 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11), (12,1), (12,13), (14,12), (14,15), (14,16)]

def roottargetg37at32 : Rooting (edge g37) :=
  ⟨0,([0, 0, 1, 0, 3, 4, 4, 4, 0, 8, 9, 9, 1, 12, 12, 14, 14]).get,([0, 1, 2, 1, 2, 3, 3, 3, 1, 2, 3, 3, 2, 3, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg37at32 : Universal (edge g37) 32 := by
  intro V _ R ht size
  exact roottargetg37at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case11 : Universal (edge g37) 32 :=
  LeafCertificates.relabel g37 g37 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg37at32) (by decide)

def g38 : Edges 18 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def roottargetg38at34 : Rooting (edge g38) :=
  ⟨0,([0, 0, 1, 0, 3, 4, 4, 4, 0, 8, 9, 9, 1, 12, 12, 12, 15, 15]).get,([0, 1, 2, 1, 2, 3, 3, 3, 1, 2, 3, 3, 2, 3, 3, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg38at34 : Universal (edge g38) 34 := by
  intro V _ R ht size
  exact roottargetg38at34.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case12 : Universal (edge g38) 34 :=
  LeafCertificates.relabel g38 g38 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg38at34) (by decide)

def g39 : Edges 19 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11), (12,1), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def roottargetg39at36 : Rooting (edge g39) :=
  ⟨0,([0, 0, 1, 0, 3, 4, 4, 4, 0, 8, 9, 9, 1, 12, 12, 12, 12, 16, 16]).get,([0, 1, 2, 1, 2, 3, 3, 3, 1, 2, 3, 3, 2, 3, 3, 3, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg39at36 : Universal (edge g39) 36 := by
  intro V _ R ht size
  exact roottargetg39at36.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case13 : Universal (edge g39) 36 :=
  LeafCertificates.relabel g39 g39 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg39at36) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow38
