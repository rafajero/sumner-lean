import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer06x02
import Sumner_PortCases01
import Sumner_PortCases09
import Sumner_PortCases15
import Sumner_PureSitesLayer05x02
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow25
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g1 : Edges 0 := []

def g2 : Edges 2 := []

def g3 : Edges 14 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (8,10), (11,8), (11,12), (11,13)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 2 :=
  LeafCertificates.relabel g2 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

def g4 : Edges 4 := [(1,0), (1,2), (1,3)]

def g5 : Edges 10 := [(1,0), (1,2), (1,3), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg4 : Universal (edge g4) 6 :=
  LeafCertificates.relabel g4 DeferredCases.g6 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

def g6 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg6 : Universal (edge g6) 8 :=
  LeafCertificates.relabel g6 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg5 : Universal (edge g5) 12 :=
  combine_pieces g5 g4 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg4) (by exact @boundg6) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 16 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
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

def g7 : Edges 19 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g8 : Edges 15 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (8,10), (8,11), (12,8), (12,13), (12,14)]

def g9 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

def g10 : Edges 8 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7)]

theorem boundg9 : Universal (edge g9) 10 :=
  LeafCertificates.relabel g9 PendantCases.g648 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg10 : Universal (edge g10) 10 :=
  LeafCertificates.relabel g10 NearLeaf.g11 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @NearLeaf.boundg11) (by decide)

theorem boundg8 : Universal (edge g8) 17 :=
  combine_pieces g8 g9 g10 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

noncomputable def a1roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g7) :=
  PortOrder.labelled g7 (PortOrder.four 0 2 15 0) (PortOrder.four 0 2 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g1 g2 g8 g1) (PortOrder.four_bounds g1 g2 g8 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg8) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g8 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg7at36 : Universal (edge g7) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g7))).get ([a1] : List (PortOrder.Rule (edge g7))).get 36 18 (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g7) 36 :=
  LeafCertificates.relabel g7 g7 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg7at36) (by decide)

def g11 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (13,12), (14,13), (15,13)]

def g12 : Edges 15 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,8), (12,11), (13,12), (14,12)]

theorem boundg12 : Universal (edge g12) 16 :=
  LeafCertificates.relabel g12 SingleBranchCases.c3135f75b4123dd5c ([3, 2, 4, 5, 7, 6, 8, 9, 10, 11, 12, 1, 0, 13, 14]).get true (by decide) (by decide) (by exact @SingleBranchCases.c6d8b28bd4eb669d9) (by decide)

def g11p0 : Rule (edge g11) :=
  labelled_rule g11 g12 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg12) (by exact @boundg1) (by decide) (by decide)

def g13 : Edges 3 := [(0,1), (0,2)]

def g14 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (6,4), (8,7), (9,8), (10,8)]

theorem boundg13 : Universal (edge g13) 4 :=
  LeafCertificates.relabel g13 DeferredCases.g49 ([0, 1, 2]).get true (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg14 : Universal (edge g14) 12 :=
  LeafCertificates.relabel g14 SingleBranchCases.cb5e7a8cc37fe2eb0 ([3, 2, 4, 5, 6, 7, 8, 1, 0, 9, 10]).get true (by decide) (by decide) (by exact @SingleBranchCases.c226284660dbb9cbb) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g11) :=
  PortOrder.labelled g11 (PortOrder.four 3 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests g13 g1 g14 g1) (PortOrder.four_bounds g13 g1 g14 g1 (by exact @boundg13) (by exact @boundg1) (by exact @boundg14) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g11.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g13 g1 g14 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed2 : Universal (edge g11) 30 :=
  SingleCatalog.equal_score ([g11p0] : List (Rule (edge g11))).get a2 15 true (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g11) 30 :=
  LeafCertificates.relabel g11 g11 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @fixed2) (by decide)

def g15 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g16 : Edges 16 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,8), (11,12), (13,11), (14,13), (15,13)]

def g17 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,8), (9,7), (10,9), (11,9)]

def g18 : Edges 8 := [(1,0), (2,0), (3,4), (5,3), (6,5), (7,5)]

theorem boundg18 : Universal (edge g18) 9 :=
  LeafCertificates.relabel g18 PureSites.g1637 ([6, 5, 7, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1637) (by decide)

theorem boundg17 : Universal (edge g17) 13 :=
  combine_pieces g17 g4 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg4) (by exact @boundg18) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 17 :=
  combine_pieces g16 g4 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg4) (by exact @boundg17) (by decide) (by decide)

def g15p0 : Rule (edge g15) :=
  labelled_rule g15 g16 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg16) (by exact @boundg1) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g15) :=
  PortOrder.labelled g15 (PortOrder.four 3 0 12 0) (PortOrder.four 4 0 13 0) (PortOrder.four 16 0 13 0)
    (PortOrder.forests g13 g1 g17 g1) (PortOrder.four_bounds g13 g1 g17 g1 (by exact @boundg13) (by exact @boundg1) (by exact @boundg17) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g15.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g13 g1 g17 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed3 : Universal (edge g15) 32 :=
  SingleCatalog.equal_score ([g15p0] : List (Rule (edge g15))).get a3 16 true (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g15) 32 :=
  LeafCertificates.relabel g15 g15 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @fixed3) (by decide)

def g19 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g20 : Edges 17 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,8), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g21 : Edges 13 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g22 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g23 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

def g24 : Edges 3 := [(1,0), (2,0)]

theorem boundg23 : Universal (edge g23) 8 :=
  LeafCertificates.relabel g23 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg24 : Universal (edge g24) 4 :=
  LeafCertificates.relabel g24 g13 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg13) (by decide)

theorem boundg22 : Universal (edge g22) 10 :=
  combine_pieces g22 g23 g24 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg23) (by exact @boundg24) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 14 :=
  combine_pieces g21 g4 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg4) (by exact @boundg22) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 18 :=
  combine_pieces g20 g4 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg4) (by exact @boundg21) (by decide) (by decide)

def g19p0 : Rule (edge g19) :=
  labelled_rule g19 g20 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg20) (by exact @boundg1) (by decide) (by decide)

noncomputable def a4roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g19) :=
  PortOrder.labelled g19 (PortOrder.four 3 0 13 0) (PortOrder.four 4 0 14 0) (PortOrder.four 17 0 14 0)
    (PortOrder.forests g13 g1 g21 g1) (PortOrder.four_bounds g13 g1 g21 g1 (by exact @boundg13) (by exact @boundg1) (by exact @boundg21) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g19.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g13 g1 g21 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed4 : Universal (edge g19) 34 :=
  SingleCatalog.equal_score ([g19p0] : List (Rule (edge g19))).get a4 17 true (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g19) 34 :=
  LeafCertificates.relabel g19 g19 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @fixed4) (by decide)

def g25 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (13,12), (13,14), (13,15)]

def g26 : Edges 15 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,8), (12,11), (12,13), (12,14)]

theorem boundg26 : Universal (edge g26) 16 :=
  LeafCertificates.relabel g26 SingleBranchCases.cd9a2523627eabad8 ([0, 12, 13, 14, 2, 1, 3, 4, 9, 10, 11, 6, 5, 7, 8]).get true (by decide) (by decide) (by exact @SingleBranchCases.cee007342637b11bc) (by decide)

def g25p0 : Rule (edge g25) :=
  labelled_rule g25 g26 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg26) (by exact @boundg1) (by decide) (by decide)

def g27 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (6,4), (8,7), (8,9), (8,10)]

theorem boundg27 : Universal (edge g27) 12 :=
  LeafCertificates.relabel g27 SingleBranchCases.ce53dbd5099375142 ([2, 1, 3, 4, 9, 0, 10, 6, 5, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.c5441ab5031a13c12) (by decide)

noncomputable def a5roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g25) :=
  PortOrder.labelled g25 (PortOrder.four 3 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests g13 g1 g27 g1) (PortOrder.four_bounds g13 g1 g27 g1 (by exact @boundg13) (by exact @boundg1) (by exact @boundg27) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g25.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g13 g1 g27 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed5 : Universal (edge g25) 30 :=
  SingleCatalog.equal_score ([g25p0] : List (Rule (edge g25))).get a5 15 true (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g25) 30 :=
  LeafCertificates.relabel g25 g25 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @fixed5) (by decide)

def g28 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g29 : Edges 16 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,8), (11,12), (13,11), (13,14), (13,15)]

def g30 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,8), (9,7), (9,10), (9,11)]

def g31 : Edges 8 := [(1,0), (2,0), (3,4), (5,3), (5,6), (5,7)]

theorem boundg31 : Universal (edge g31) 9 :=
  LeafCertificates.relabel g31 PureSites.g1557 ([6, 5, 7, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1557) (by decide)

theorem boundg30 : Universal (edge g30) 13 :=
  combine_pieces g30 g4 g31 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg4) (by exact @boundg31) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 17 :=
  combine_pieces g29 g4 g30 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg4) (by exact @boundg30) (by decide) (by decide)

def g28p0 : Rule (edge g28) :=
  labelled_rule g28 g29 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg29) (by exact @boundg1) (by decide) (by decide)

noncomputable def a6roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g28) :=
  PortOrder.labelled g28 (PortOrder.four 3 0 12 0) (PortOrder.four 4 0 13 0) (PortOrder.four 16 0 13 0)
    (PortOrder.forests g13 g1 g30 g1) (PortOrder.four_bounds g13 g1 g30 g1 (by exact @boundg13) (by exact @boundg1) (by exact @boundg30) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g28.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g13 g1 g30 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed6 : Universal (edge g28) 32 :=
  SingleCatalog.equal_score ([g28p0] : List (Rule (edge g28))).get a6 16 true (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g28) 32 :=
  LeafCertificates.relabel g28 g28 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @fixed6) (by decide)

def g32 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g33 : Edges 17 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,8), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g34 : Edges 13 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g35 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (6,7), (6,8)]

theorem boundg35 : Universal (edge g35) 10 :=
  combine_pieces g35 g6 g24 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg6) (by exact @boundg24) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 14 :=
  combine_pieces g34 g4 g35 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg4) (by exact @boundg35) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 18 :=
  combine_pieces g33 g4 g34 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg4) (by exact @boundg34) (by decide) (by decide)

def g32p0 : Rule (edge g32) :=
  labelled_rule g32 g33 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg33) (by exact @boundg1) (by decide) (by decide)

noncomputable def a7roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g32) :=
  PortOrder.labelled g32 (PortOrder.four 3 0 13 0) (PortOrder.four 4 0 14 0) (PortOrder.four 17 0 14 0)
    (PortOrder.forests g13 g1 g34 g1) (PortOrder.four_bounds g13 g1 g34 g1 (by exact @boundg13) (by exact @boundg1) (by exact @boundg34) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g32.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g13 g1 g34 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed7 : Universal (edge g32) 34 :=
  SingleCatalog.equal_score ([g32p0] : List (Rule (edge g32))).get a7 17 true (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g32) 34 :=
  LeafCertificates.relabel g32 g32 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @fixed7) (by decide)

def g36 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (13,12), (14,13), (15,13)]

def g37 : Edges 4 := [(1,0), (1,2), (3,2)]

def g38 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7)]

theorem boundg37 : Universal (edge g37) 4 :=
  LeafCertificates.relabel g37 PortBatch.g8 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem boundg38 : Universal (edge g38) 11 :=
  LeafCertificates.relabel g38 PortBatch.g562 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg562) (by decide)

noncomputable def a8roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g36) :=
  PortOrder.labelled g36 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0)
    (PortOrder.forests g1 g37 g38 g1) (PortOrder.four_bounds g1 g37 g38 g1 (by exact @boundg1) (by exact @boundg37) (by exact @boundg38) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g36.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g37 g38 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg36at30 : Universal (edge g36) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g36))).get ([a8] : List (PortOrder.Rule (edge g36))).get 30 15 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g36) 30 :=
  LeafCertificates.relabel g36 g36 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg36at30) (by decide)

def g39 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (14,12), (15,14), (16,14)]

def g40 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (8,6), (9,8), (10,8)]

def g41 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

def g42 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

theorem boundg41 : Universal (edge g41) 8 :=
  LeafCertificates.relabel g41 NearLeaf.g16 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

theorem boundg42 : Universal (edge g42) 8 :=
  LeafCertificates.relabel g42 g23 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg23) (by decide)

theorem boundg40 : Universal (edge g40) 13 :=
  combine_pieces g40 g41 g42 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg41) (by exact @boundg42) (by decide) (by decide)

noncomputable def a9roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g39) :=
  PortOrder.labelled g39 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g37 g40 g1) (PortOrder.four_bounds g1 g37 g40 g1 (by exact @boundg1) (by exact @boundg37) (by exact @boundg40) (by exact @boundg1))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g39.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g37 g40 g1) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg39at32 : Universal (edge g39) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g39))).get ([a9] : List (PortOrder.Rule (edge g39))).get 32 16 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g39) 32 :=
  LeafCertificates.relabel g39 g39 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg39at32) (by decide)

def g43 : Edges 18 := [(0,1), (0,8), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g44 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g45 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg45 : Universal (edge g45) 10 :=
  LeafCertificates.relabel g45 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg44 : Universal (edge g44) 15 :=
  combine_pieces g44 g41 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg41) (by exact @boundg45) (by decide) (by decide)

noncomputable def a10roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g43) :=
  PortOrder.labelled g43 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests g1 g37 g44 g1) (PortOrder.four_bounds g1 g37 g44 g1 (by exact @boundg1) (by exact @boundg37) (by exact @boundg44) (by exact @boundg1))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g43.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g37 g44 g1) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg43at34 : Universal (edge g43) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g43))).get ([a10] : List (PortOrder.Rule (edge g43))).get 34 17 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g43) 34 :=
  LeafCertificates.relabel g43 g43 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg43at34) (by decide)

def g46 : Edges 19 := [(0,1), (0,8), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g47 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (6,9), (10,6), (11,10), (12,10)]

def g48 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (6,5), (7,5)]

theorem boundg48 : Universal (edge g48) 12 :=
  LeafCertificates.relabel g48 PortBatch.g837 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg837) (by decide)

theorem boundg47 : Universal (edge g47) 16 :=
  combine_pieces g47 g48 g41 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg48) (by exact @boundg41) (by decide) (by decide)

noncomputable def a11roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g46) :=
  PortOrder.labelled g46 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests g1 g37 g47 g1) (PortOrder.four_bounds g1 g37 g47 g1 (by exact @boundg1) (by exact @boundg37) (by exact @boundg47) (by exact @boundg1))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g46.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g37 g47 g1) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg46at36 : Universal (edge g46) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g46))).get ([a11] : List (PortOrder.Rule (edge g46))).get 36 18 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g46) 36 :=
  LeafCertificates.relabel g46 g46 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg46at36) (by decide)

def g49 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (13,12), (13,14), (13,15)]

def g50 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (7,8), (7,9)]

theorem boundg50 : Universal (edge g50) 12 :=
  LeafCertificates.relabel g50 PortBatch.g558 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg558) (by decide)

noncomputable def a12roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g49) :=
  PortOrder.labelled g49 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g37 g50 g1) (PortOrder.four_bounds g1 g37 g50 g1 (by exact @boundg1) (by exact @boundg37) (by exact @boundg50) (by exact @boundg1))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g49.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g37 g50 g1) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg49at30 : Universal (edge g49) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g49))).get ([a12] : List (PortOrder.Rule (edge g49))).get 30 15 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g49) 30 :=
  LeafCertificates.relabel g49 g49 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg49at30) (by decide)

def g51 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (14,12), (14,15), (14,16)]

def g52 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (8,6), (8,9), (8,10)]

def g53 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg53 : Universal (edge g53) 8 :=
  LeafCertificates.relabel g53 g6 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg6) (by decide)

theorem boundg52 : Universal (edge g52) 13 :=
  combine_pieces g52 g41 g53 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg41) (by exact @boundg53) (by decide) (by decide)

noncomputable def a13roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g51) :=
  PortOrder.labelled g51 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g37 g52 g1) (PortOrder.four_bounds g1 g37 g52 g1 (by exact @boundg1) (by exact @boundg37) (by exact @boundg52) (by exact @boundg1))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g51.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g37 g52 g1) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg51at32 : Universal (edge g51) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g51))).get ([a13] : List (PortOrder.Rule (edge g51))).get 32 16 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g51) 32 :=
  LeafCertificates.relabel g51 g51 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg51at32) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow25
