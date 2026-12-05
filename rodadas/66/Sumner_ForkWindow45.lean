import Sumner_EqualScore
import Sumner_PortCases15
import Sumner_PureSitesLayer06x01
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow45
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g1 : Edges 16 := [(1,0), (1,2), (1,3), (5,4), (5,6), (8,7), (9,7), (10,7), (11,12), (13,11), (13,14), (13,15)]

def g2 : Edges 0 := []

def g3 : Edges 4 := [(1,0), (1,2), (1,3)]

def g4 : Edges 12 := [(1,0), (1,2), (4,3), (5,3), (6,3), (7,8), (9,7), (9,10), (9,11)]

theorem boundg3 : Universal (edge g3) 6 :=
  LeafCertificates.relabel g3 DeferredCases.g6 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

def g5 : Edges 4 := [(1,0), (2,0), (3,0)]

def g6 : Edges 8 := [(1,0), (1,2), (3,4), (5,3), (5,6), (5,7)]

theorem boundg5 : Universal (edge g5) 6 :=
  LeafCertificates.relabel g5 g3 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg3) (by decide)

theorem boundg6 : Universal (edge g6) 9 :=
  LeafCertificates.relabel g6 PureSites.g1500 ([0, 1, 2, 5, 6, 4, 3, 7]).get true (by decide) (by decide) (by exact @PureSites.boundg1500) (by decide)

theorem boundg4 : Universal (edge g4) 13 :=
  combine_pieces g4 g5 g6 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 17 :=
  combine_pieces g1 g3 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 0 :=
  LeafCertificates.relabel g2 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g7 : Edges 3 := [(0,1), (0,2)]

theorem boundg7 : Universal (edge g7) 4 :=
  LeafCertificates.relabel g7 DeferredCases.g49 ([0, 1, 2]).get true (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

noncomputable def a0roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 3 0 12 0) (PortOrder.four 4 0 13 0) (PortOrder.four 16 0 13 0)
    (PortOrder.forests g7 g2 g4 g2) (PortOrder.four_bounds g7 g2 g4 g2 (by exact @boundg7) (by exact @boundg2) (by exact @boundg4) (by exact @boundg2))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g7 g2 g4 g2) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed0 : Universal (edge g0) 32 :=
  SingleCatalog.equal_score ([g0p0] : List (Rule (edge g0))).get a0 16 true (by decide) (by decide) (by decide)

theorem case0 : Universal (edge g0) 32 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @fixed0) (by decide)

def g8 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g9 : Edges 17 := [(1,0), (1,2), (1,3), (5,4), (5,6), (8,7), (9,7), (10,7), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g10 : Edges 13 := [(1,0), (1,2), (4,3), (5,3), (6,3), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g11 : Edges 9 := [(1,0), (1,2), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g12 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

def g13 : Edges 3 := [(1,0), (1,2)]

theorem boundg12 : Universal (edge g12) 8 :=
  LeafCertificates.relabel g12 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg13 : Universal (edge g13) 4 :=
  LeafCertificates.relabel g13 g7 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg7) (by decide)

theorem boundg11 : Universal (edge g11) 10 :=
  combine_pieces g11 g12 g13 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg12) (by exact @boundg13) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 14 :=
  combine_pieces g10 g5 g11 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg5) (by exact @boundg11) (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 18 :=
  combine_pieces g9 g3 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg3) (by exact @boundg10) (by decide) (by decide)

def g8p0 : Rule (edge g8) :=
  labelled_rule g8 g9 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

noncomputable def a1roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g8) :=
  PortOrder.labelled g8 (PortOrder.four 3 0 13 0) (PortOrder.four 4 0 14 0) (PortOrder.four 17 0 14 0)
    (PortOrder.forests g7 g2 g10 g2) (PortOrder.four_bounds g7 g2 g10 g2 (by exact @boundg7) (by exact @boundg2) (by exact @boundg10) (by exact @boundg2))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g7 g2 g10 g2) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed1 : Universal (edge g8) 34 :=
  SingleCatalog.equal_score ([g8p0] : List (Rule (edge g8))).get a1 17 true (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g8) 34 :=
  LeafCertificates.relabel g8 g8 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @fixed1) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow45
