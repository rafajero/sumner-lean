import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren12
import Sumner_PortCases12
import Sumner_PortCases15
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer06x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow22
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g1 : Edges 17 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (9,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g2 : Edges 0 := []

def g3 : Edges 4 := [(1,0), (1,2), (1,3)]

def g4 : Edges 13 := [(1,0), (1,2), (1,3), (5,4), (5,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg3 : Universal (edge g3) 6 :=
  LeafCertificates.relabel g3 DeferredCases.g6 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

def g5 : Edges 9 := [(1,0), (1,2), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g6 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

def g7 : Edges 3 := [(1,0), (1,2)]

theorem boundg6 : Universal (edge g6) 8 :=
  LeafCertificates.relabel g6 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg7 : Universal (edge g7) 4 :=
  LeafCertificates.relabel g7 DeferredCases.g49 ([1, 0, 2]).get true (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg5 : Universal (edge g5) 10 :=
  combine_pieces g5 g6 g7 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 14 :=
  combine_pieces g4 g3 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg3) (by exact @boundg5) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 18 :=
  combine_pieces g1 g3 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 0 :=
  LeafCertificates.relabel g2 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g8 : Edges 3 := [(0,1), (0,2)]

theorem boundg8 : Universal (edge g8) 4 :=
  LeafCertificates.relabel g8 g7 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg7) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 3 0 13 0) (PortOrder.four 4 0 14 0) (PortOrder.four 17 0 14 0)
    (PortOrder.forests g8 g2 g4 g2) (PortOrder.four_bounds g8 g2 g4 g2 (by exact @boundg8) (by exact @boundg2) (by exact @boundg4) (by exact @boundg2))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g2 g4 g2) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed0 : Universal (edge g0) 34 :=
  SingleCatalog.equal_score ([g0p0] : List (Rule (edge g0))).get a0 17 true (by decide) (by decide) (by decide)

theorem case0 : Universal (edge g0) 34 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @fixed0) (by decide)

def g9 : Edges 19 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g10 : Edges 18 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (9,10), (11,12), (11,13), (11,14), (15,11), (16,15), (17,15)]

def g11 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

def g12 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (9,10)]

theorem boundg11 : Universal (edge g11) 10 :=
  LeafCertificates.relabel g11 PortBatch.g843 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg12 : Universal (edge g12) 12 :=
  LeafCertificates.relabel g12 SingleBranchCases.c27f5d0888828a199 ([2, 1, 3, 4, 6, 5, 7, 8, 0, 9, 10]).get true (by decide) (by decide) (by exact @SingleBranchCases.c6bce324a84cd929f) (by decide)

theorem boundg10 : Universal (edge g10) 19 :=
  combine_pieces g10 g11 g12 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 12 (by exact @boundg11) (by exact @boundg12) (by decide) (by decide)

def g9p0 : Rule (edge g9) :=
  labelled_rule g9 g10 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @boundg10) (by exact @boundg2) (by decide) (by decide)

def g13 : Edges 14 := [(1,0), (1,2), (1,3), (5,4), (5,6), (7,8), (7,9), (7,10), (11,7), (12,11), (13,11)]

def g14 : Edges 7 := [(1,0), (1,2), (1,3), (5,4), (5,6)]

theorem boundg14 : Universal (edge g14) 8 :=
  LeafCertificates.relabel g14 PortBatch.g655 ([1, 0, 2, 3, 5, 4, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg13 : Universal (edge g13) 15 :=
  combine_pieces g13 g11 g14 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg11) (by exact @boundg14) (by decide) (by decide)

noncomputable def a1roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 14 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g9) :=
  PortOrder.labelled g9 (PortOrder.four 3 0 14 0) (PortOrder.four 4 0 15 0) (PortOrder.four 18 0 15 0)
    (PortOrder.forests g8 g2 g13 g2) (PortOrder.four_bounds g8 g2 g13 g2 (by exact @boundg8) (by exact @boundg2) (by exact @boundg13) (by exact @boundg2))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g2 g13 g2) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed1 : Universal (edge g9) 36 :=
  SingleCatalog.equal_score ([g9p0] : List (Rule (edge g9))).get a1 18 true (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g9) 36 :=
  LeafCertificates.relabel g9 g9 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @fixed1) (by decide)

def g15 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (13,12), (13,14), (13,15)]

def g16 : Edges 15 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (9,10), (12,11), (12,13), (12,14)]

def g17 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (5,6), (8,7), (8,9), (8,10)]

theorem boundg17 : Universal (edge g17) 12 :=
  LeafCertificates.relabel g17 g12 ([0, 1, 2, 3, 8, 9, 10, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg12) (by decide)

theorem boundg16 : Universal (edge g16) 16 :=
  combine_pieces g16 g3 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg3) (by exact @boundg17) (by decide) (by decide)

def g15p0 : Rule (edge g15) :=
  labelled_rule g15 g16 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg16) (by exact @boundg2) (by decide) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g15) :=
  PortOrder.labelled g15 (PortOrder.four 3 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests g8 g2 g17 g2) (PortOrder.four_bounds g8 g2 g17 g2 (by exact @boundg8) (by exact @boundg2) (by exact @boundg17) (by exact @boundg2))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g15.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g2 g17 g2) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed2 : Universal (edge g15) 30 :=
  SingleCatalog.equal_score ([g15p0] : List (Rule (edge g15))).get a2 15 true (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g15) 30 :=
  LeafCertificates.relabel g15 g15 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @fixed2) (by decide)

def g18 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g19 : Edges 16 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (9,10), (11,12), (13,11), (13,14), (13,15)]

def g20 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (5,6), (7,8), (9,7), (9,10), (9,11)]

def g21 : Edges 8 := [(1,0), (1,2), (3,4), (5,3), (5,6), (5,7)]

theorem boundg21 : Universal (edge g21) 9 :=
  LeafCertificates.relabel g21 PureSites.g1500 ([0, 1, 2, 5, 6, 4, 3, 7]).get true (by decide) (by decide) (by exact @PureSites.boundg1500) (by decide)

theorem boundg20 : Universal (edge g20) 13 :=
  combine_pieces g20 g3 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg3) (by exact @boundg21) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 17 :=
  combine_pieces g19 g3 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg3) (by exact @boundg20) (by decide) (by decide)

def g18p0 : Rule (edge g18) :=
  labelled_rule g18 g19 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg19) (by exact @boundg2) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g18) :=
  PortOrder.labelled g18 (PortOrder.four 3 0 12 0) (PortOrder.four 4 0 13 0) (PortOrder.four 16 0 13 0)
    (PortOrder.forests g8 g2 g20 g2) (PortOrder.four_bounds g8 g2 g20 g2 (by exact @boundg8) (by exact @boundg2) (by exact @boundg20) (by exact @boundg2))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g18.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g2 g20 g2) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed3 : Universal (edge g18) 32 :=
  SingleCatalog.equal_score ([g18p0] : List (Rule (edge g18))).get a3 16 true (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g18) 32 :=
  LeafCertificates.relabel g18 g18 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @fixed3) (by decide)

def g22 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g23 : Edges 17 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (9,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g24 : Edges 13 := [(1,0), (1,2), (1,3), (5,4), (5,6), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g25 : Edges 9 := [(1,0), (1,2), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g26 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg26 : Universal (edge g26) 8 :=
  LeafCertificates.relabel g26 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg25 : Universal (edge g25) 10 :=
  combine_pieces g25 g26 g7 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg26) (by exact @boundg7) (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 14 :=
  combine_pieces g24 g3 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg3) (by exact @boundg25) (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 18 :=
  combine_pieces g23 g3 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg3) (by exact @boundg24) (by decide) (by decide)

def g22p0 : Rule (edge g22) :=
  labelled_rule g22 g23 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg23) (by exact @boundg2) (by decide) (by decide)

noncomputable def a4roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g22) :=
  PortOrder.labelled g22 (PortOrder.four 3 0 13 0) (PortOrder.four 4 0 14 0) (PortOrder.four 17 0 14 0)
    (PortOrder.forests g8 g2 g24 g2) (PortOrder.four_bounds g8 g2 g24 g2 (by exact @boundg8) (by exact @boundg2) (by exact @boundg24) (by exact @boundg2))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g22.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g2 g24 g2) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed4 : Universal (edge g22) 34 :=
  SingleCatalog.equal_score ([g22p0] : List (Rule (edge g22))).get a4 17 true (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g22) 34 :=
  LeafCertificates.relabel g22 g22 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @fixed4) (by decide)

def g27 : Edges 19 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g28 : Edges 18 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (9,10), (11,12), (11,13), (11,14), (15,11), (15,16), (15,17)]

def g29 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

theorem boundg29 : Universal (edge g29) 10 :=
  LeafCertificates.relabel g29 PendantCases.g648 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg28 : Universal (edge g28) 19 :=
  combine_pieces g28 g29 g12 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 12 (by exact @boundg29) (by exact @boundg12) (by decide) (by decide)

def g27p0 : Rule (edge g27) :=
  labelled_rule g27 g28 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @boundg28) (by exact @boundg2) (by decide) (by decide)

def g30 : Edges 14 := [(1,0), (1,2), (1,3), (5,4), (5,6), (7,8), (7,9), (7,10), (11,7), (11,12), (11,13)]

theorem boundg30 : Universal (edge g30) 15 :=
  combine_pieces g30 g29 g14 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg29) (by exact @boundg14) (by decide) (by decide)

noncomputable def a5roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 14 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g27) :=
  PortOrder.labelled g27 (PortOrder.four 3 0 14 0) (PortOrder.four 4 0 15 0) (PortOrder.four 18 0 15 0)
    (PortOrder.forests g8 g2 g30 g2) (PortOrder.four_bounds g8 g2 g30 g2 (by exact @boundg8) (by exact @boundg2) (by exact @boundg30) (by exact @boundg2))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g27.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g2 g30 g2) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed5 : Universal (edge g27) 36 :=
  SingleCatalog.equal_score ([g27p0] : List (Rule (edge g27))).get a5 18 true (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g27) 36 :=
  LeafCertificates.relabel g27 g27 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @fixed5) (by decide)

def g31 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (9,11), (12,0), (13,12), (14,13), (15,13)]

def g32 : Edges 2 := []

def g33 : Edges 12 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (9,8), (10,9), (11,9)]

theorem boundg32 : Universal (edge g32) 2 :=
  LeafCertificates.relabel g32 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg33 : Universal (edge g33) 13 :=
  LeafCertificates.relabel g33 SingleBranchCases.cf1caf74df9894487 ([4, 3, 5, 6, 8, 7, 9, 10, 11, 0, 1, 2]).get false (by decide) (by decide) (by exact @SingleBranchCases.c567ee556e13fa8aa) (by decide)

noncomputable def a6roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g31) :=
  PortOrder.labelled g31 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g2 g32 g33 g2) (PortOrder.four_bounds g2 g32 g33 g2 (by exact @boundg2) (by exact @boundg32) (by exact @boundg33) (by exact @boundg2))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g31.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g32 g33 g2) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg31at30 : Universal (edge g31) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g31))).get ([a6] : List (PortOrder.Rule (edge g31))).get 30 15 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g31) 30 :=
  LeafCertificates.relabel g31 g31 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg31at30) (by decide)

def g34 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (9,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g35 : Edges 13 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (10,8), (11,10), (12,10)]

def g36 : Edges 4 := [(0,1), (2,1), (3,1)]

def g37 : Edges 9 := [(0,1), (2,1), (3,1), (4,5), (6,4), (7,6), (8,6)]

theorem boundg36 : Universal (edge g36) 6 :=
  LeafCertificates.relabel g36 g3 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg3) (by decide)

theorem boundg37 : Universal (edge g37) 10 :=
  LeafCertificates.relabel g37 PilotChildren.g462 ([4, 3, 5, 6, 0, 7, 1, 2, 8]).get true (by decide) (by decide) (by exact @PilotChildren.boundg462) (by decide)

theorem boundg35 : Universal (edge g35) 14 :=
  combine_pieces g35 g36 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg36) (by exact @boundg37) (by decide) (by decide)

noncomputable def a7roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g34) :=
  PortOrder.labelled g34 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g2 g32 g35 g2) (PortOrder.four_bounds g2 g32 g35 g2 (by exact @boundg2) (by exact @boundg32) (by exact @boundg35) (by exact @boundg2))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g34.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g32 g35 g2) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg34at32 : Universal (edge g34) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g34))).get ([a7] : List (PortOrder.Rule (edge g34))).get 32 16 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g34) 32 :=
  LeafCertificates.relabel g34 g34 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg34at32) (by decide)

def g38 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g39 : Edges 14 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g40 : Edges 10 := [(0,1), (2,1), (3,1), (4,5), (4,6), (7,4), (8,7), (9,7)]

theorem boundg40 : Universal (edge g40) 12 :=
  combine_pieces g40 g36 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg36) (by exact @boundg6) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 16 :=
  combine_pieces g39 g36 g40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg36) (by exact @boundg40) (by decide) (by decide)

noncomputable def a8roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g38) :=
  PortOrder.labelled g38 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g2 g32 g39 g2) (PortOrder.four_bounds g2 g32 g39 g2 (by exact @boundg2) (by exact @boundg32) (by exact @boundg39) (by exact @boundg2))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g38.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g32 g39 g2) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg38at34 : Universal (edge g38) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g38))).get ([a8] : List (PortOrder.Rule (edge g38))).get 34 17 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g38) 34 :=
  LeafCertificates.relabel g38 g38 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg38at34) (by decide)

def g41 : Edges 19 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g42 : Edges 15 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (8,10), (8,11), (12,8), (13,12), (14,12)]

def g43 : Edges 8 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5)]

theorem boundg43 : Universal (edge g43) 10 :=
  LeafCertificates.relabel g43 NearLeaf.g11 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @NearLeaf.boundg11) (by decide)

theorem boundg42 : Universal (edge g42) 17 :=
  combine_pieces g42 g11 g43 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg11) (by exact @boundg43) (by decide) (by decide)

noncomputable def a9roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g41) :=
  PortOrder.labelled g41 (PortOrder.four 0 2 15 0) (PortOrder.four 0 2 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g2 g32 g42 g2) (PortOrder.four_bounds g2 g32 g42 g2 (by exact @boundg2) (by exact @boundg32) (by exact @boundg42) (by exact @boundg2))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g41.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g32 g42 g2) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg41at36 : Universal (edge g41) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g41))).get ([a9] : List (PortOrder.Rule (edge g41))).get 36 18 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g41) 36 :=
  LeafCertificates.relabel g41 g41 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg41at36) (by decide)

def g44 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (9,11), (12,0), (13,12), (13,14), (13,15)]

def g45 : Edges 12 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (9,8), (9,10), (9,11)]

theorem boundg45 : Universal (edge g45) 14 :=
  LeafCertificates.relabel g45 SingleBranchCases.c499c02101933df31 ([2, 1, 3, 4, 6, 5, 7, 8, 0, 9, 10, 11]).get false (by decide) (by decide) (by exact @SingleBranchCases.cb2126c31513eb970) (by decide)

noncomputable def a10roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g44) :=
  PortOrder.labelled g44 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g2 g32 g45 g2) (PortOrder.four_bounds g2 g32 g45 g2 (by exact @boundg2) (by exact @boundg32) (by exact @boundg45) (by exact @boundg2))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g44.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g32 g45 g2) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg44at30 : Universal (edge g44) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g44))).get ([a10] : List (PortOrder.Rule (edge g44))).get 30 15 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g44) 30 :=
  LeafCertificates.relabel g44 g44 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg44at30) (by decide)

def g46 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (9,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g47 : Edges 13 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (10,8), (10,11), (10,12)]

def g48 : Edges 9 := [(0,1), (2,1), (3,1), (4,5), (6,4), (6,7), (6,8)]

theorem boundg48 : Universal (edge g48) 11 :=
  LeafCertificates.relabel g48 PureSites.g1363 ([5, 6, 7, 8, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1363) (by decide)

theorem boundg47 : Universal (edge g47) 15 :=
  combine_pieces g47 g36 g48 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg36) (by exact @boundg48) (by decide) (by decide)

noncomputable def a11roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g46) :=
  PortOrder.labelled g46 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g2 g32 g47 g2) (PortOrder.four_bounds g2 g32 g47 g2 (by exact @boundg2) (by exact @boundg32) (by exact @boundg47) (by exact @boundg2))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g46.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g32 g47 g2) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg46at32 : Universal (edge g46) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g46))).get ([a11] : List (PortOrder.Rule (edge g46))).get 32 16 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g46) 32 :=
  LeafCertificates.relabel g46 g46 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg46at32) (by decide)

def g49 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g50 : Edges 14 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g51 : Edges 10 := [(0,1), (2,1), (3,1), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg51 : Universal (edge g51) 12 :=
  combine_pieces g51 g36 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg36) (by exact @boundg26) (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 16 :=
  combine_pieces g50 g36 g51 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg36) (by exact @boundg51) (by decide) (by decide)

noncomputable def a12roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g49) :=
  PortOrder.labelled g49 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g2 g32 g50 g2) (PortOrder.four_bounds g2 g32 g50 g2 (by exact @boundg2) (by exact @boundg32) (by exact @boundg50) (by exact @boundg2))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g49.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g32 g50 g2) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg49at34 : Universal (edge g49) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g49))).get ([a12] : List (PortOrder.Rule (edge g49))).get 34 17 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g49) 34 :=
  LeafCertificates.relabel g49 g49 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg49at34) (by decide)

def g52 : Edges 19 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g53 : Edges 15 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (8,10), (8,11), (12,8), (12,13), (12,14)]

theorem boundg53 : Universal (edge g53) 17 :=
  combine_pieces g53 g29 g43 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg29) (by exact @boundg43) (by decide) (by decide)

noncomputable def a13roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g52) :=
  PortOrder.labelled g52 (PortOrder.four 0 2 15 0) (PortOrder.four 0 2 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g2 g32 g53 g2) (PortOrder.four_bounds g2 g32 g53 g2 (by exact @boundg2) (by exact @boundg32) (by exact @boundg53) (by exact @boundg2))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g52.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g32 g53 g2) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg52at36 : Universal (edge g52) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g52))).get ([a13] : List (PortOrder.Rule (edge g52))).get 36 18 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g52) 36 :=
  LeafCertificates.relabel g52 g52 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg52at36) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow22
