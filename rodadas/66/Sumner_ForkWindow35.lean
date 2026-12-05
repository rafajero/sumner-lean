import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren10
import Sumner_PilotChildren19
import Sumner_PilotChildren23
import Sumner_PortCases04
import Sumner_PortCases15
import Sumner_PortPilotPieces
import Sumner_PureSites02
import Sumner_PureSitesLayer05x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow35
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (7,10), (11,0), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g1 : Edges 0 := []

def g2 : Edges 3 := []

def g3 : Edges 13 := [(1,0), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 3 :=
  LeafCertificates.relabel g2 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

def g4 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g5 : Edges 4 := [(0,1), (0,2), (0,3)]

def g6 : Edges 3 := [(1,0), (2,0)]

def g7 : Edges 5 := [(1,0), (2,0)]

theorem boundg6 : Universal (edge g6) 4 :=
  LeafCertificates.relabel g6 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg7 : Universal (edge g7) 5 :=
  LeafCertificates.relabel g7 PilotChildren.g356 ([0, 3, 4, 1, 2]).get true (by decide) (by decide) (by exact @PilotChildren.boundg356) (by decide)

def g4p3 : Rule (edge g4) :=
  labelled_rule g4 g6 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g8 : Edges 2 := []

def g9 : Edges 6 := [(1,0), (2,0), (3,2), (3,4), (3,5)]

theorem boundg8 : Universal (edge g8) 2 :=
  LeafCertificates.relabel g8 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg9 : Universal (edge g9) 8 :=
  LeafCertificates.relabel g9 PilotChildren.g862 ([4, 5, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

def g4p6 : Rule (edge g4) :=
  labelled_rule g4 g8 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

def g10 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,3), (7,6)]

def g11 : Edges 2 := [(1,0)]

theorem boundg11 : Universal (edge g11) 2 :=
  LeafCertificates.relabel g11 DeferredCases.g3 ([1, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

def g10p3 : Rule (edge g10) :=
  labelled_rule g10 g11 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg11) (by exact @boundg7) (by decide) (by decide)

def g12 : Edges 7 := [(1,0), (2,1), (2,3), (2,4), (5,2), (6,5)]

theorem boundg12 : Universal (edge g12) 9 :=
  LeafCertificates.relabel g12 PilotChildren.g724 ([5, 0, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PilotChildren.boundg724) (by decide)

def g10p1 : Rule (edge g10) :=
  labelled_rule g10 g1 g12 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg1) (by exact @boundg12) (by decide) (by decide)

def g13 : Edges 1 := []

theorem boundg13 : Universal (edge g13) 1 :=
  LeafCertificates.relabel g13 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

def g10p6 : Rule (edge g10) :=
  labelled_rule g10 g13 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0]).get
    1 8 (by exact @boundg13) (by exact @boundg9) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 10 :=
  by_window ([g10p3, g10p1, g10p6] : List (Rule (edge g10))).get 10 0 5 (by decide) (by decide)

def g4p7 : Rule (edge g4) :=
  labelled_rule g4 g1 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg10) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 12 :=
  by_window ([g4p3, g4p6, g4p7] : List (Rule (edge g4))).get 12 0 5 (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 6 :=
  LeafCertificates.relabel g5 DeferredCases.g6 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg3 : Universal (edge g3) 15 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 16 15 0)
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

def g14 : Edges 19 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (7,10), (11,0), (12,11), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g15 : Edges 14 := [(1,0), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9), (7,10), (11,7), (12,11), (13,11)]

def g16 : Edges 10 := [(1,0), (2,0), (3,2), (3,4), (3,5), (3,6), (7,3), (8,7), (9,7)]

def g17 : Edges 6 := [(1,0), (2,0)]

theorem boundg17 : Universal (edge g17) 6 :=
  LeafCertificates.relabel g17 DeferredCases.g48 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @DeferredCases.boundg48) (by decide)

def g16p3 : Rule (edge g16) :=
  labelled_rule g16 g6 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg6) (by exact @boundg17) (by decide) (by decide)

def g18 : Edges 7 := [(1,0), (2,0), (3,2), (3,4), (3,5), (3,6)]

theorem boundg18 : Universal (edge g18) 11 :=
  LeafCertificates.relabel g18 PilotChildren.g861 ([5, 6, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PilotChildren.boundg861) (by decide)

def g16p7 : Rule (edge g16) :=
  labelled_rule g16 g8 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 11 (by exact @boundg8) (by exact @boundg18) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 15 :=
  by_window ([g16p3, g16p7] : List (Rule (edge g16))).get 15 2 6 (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 16 :=
  combine_pieces g15 g16 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 6 (by exact @boundg16) (by exact @boundg5) (by decide) (by decide)

noncomputable def a1roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g14) :=
  PortOrder.labelled g14 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests g1 g2 g15 g1) (PortOrder.four_bounds g1 g2 g15 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg15) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g14.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g15 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg14at36 : Universal (edge g14) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g14))).get ([a1] : List (PortOrder.Rule (edge g14))).get 36 18 (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g14) 36 :=
  LeafCertificates.relabel g14 g14 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg14at36) (by decide)

def g19 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (7,10), (11,0), (12,11), (13,12), (13,14), (13,15)]

def g20 : Edges 11 := [(1,0), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7), (8,9), (8,10)]

def g21 : Edges 7 := [(1,0), (2,0), (3,2), (4,3), (4,5), (4,6)]

theorem boundg21 : Universal (edge g21) 10 :=
  LeafCertificates.relabel g21 PureSites.g1337 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1337) (by decide)

theorem boundg20 : Universal (edge g20) 13 :=
  combine_pieces g20 g21 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg21) (by exact @boundg5) (by decide) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g19) :=
  PortOrder.labelled g19 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g2 g20 g1) (PortOrder.four_bounds g1 g2 g20 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg20) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g19.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g20 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg19at30 : Universal (edge g19) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g19))).get ([a2] : List (PortOrder.Rule (edge g19))).get 30 15 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g19) 30 :=
  LeafCertificates.relabel g19 g19 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg19at30) (by decide)

def g22 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (7,10), (11,0), (12,11), (12,13), (14,12), (14,15), (14,16)]

def g23 : Edges 12 := [(1,0), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (9,7), (9,10), (9,11)]

def g24 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (5,3), (5,6), (5,7)]

def g25 : Edges 7 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg25 : Universal (edge g25) 7 :=
  LeafCertificates.relabel g25 SingleBranchCases.c2f47caf7cc521968 ([0, 1, 4, 5, 6, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.c7510264fea5dbd70) (by decide)

def g24p5 : Rule (edge g24) :=
  labelled_rule g24 g1 g25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg25) (by decide) (by decide)

def g26 : Edges 3 := [(0,1), (0,2)]

def g27 : Edges 4 := [(1,0), (2,0)]

theorem boundg26 : Universal (edge g26) 4 :=
  LeafCertificates.relabel g26 g6 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg6) (by decide)

theorem boundg27 : Universal (edge g27) 4 :=
  LeafCertificates.relabel g27 DeferredCases.g56 ([1, 2, 3, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg56) (by decide)

def g24p3 : Rule (edge g24) :=
  labelled_rule g24 g26 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg26) (by exact @boundg27) (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 11 :=
  by_window ([g24p5, g24p3] : List (Rule (edge g24))).get 11 0 4 (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 14 :=
  combine_pieces g23 g24 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg24) (by exact @boundg5) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g22) :=
  PortOrder.labelled g22 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g2 g23 g1) (PortOrder.four_bounds g1 g2 g23 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg23) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g22.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g23 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg22at32 : Universal (edge g22) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g22))).get ([a3] : List (PortOrder.Rule (edge g22))).get 32 16 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g22) 32 :=
  LeafCertificates.relabel g22 g22 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg22at32) (by decide)

def g28 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (7,10), (11,0), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g29 : Edges 13 := [(1,0), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g30 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g31 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (3,5)]

theorem boundg31 : Universal (edge g31) 8 :=
  LeafCertificates.relabel g31 SingleBranchCases.c851ea67f6066d784 ([0, 1, 4, 5, 6, 7, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.c8516f48ec7bd556e) (by decide)

def g30p6 : Rule (edge g30) :=
  labelled_rule g30 g1 g31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg31) (by decide) (by decide)

def g30p3 : Rule (edge g30) :=
  labelled_rule g30 g26 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg26) (by exact @boundg7) (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 12 :=
  by_window ([g30p6, g30p3] : List (Rule (edge g30))).get 12 0 5 (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 15 :=
  combine_pieces g29 g30 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @boundg30) (by exact @boundg5) (by decide) (by decide)

noncomputable def a4roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g28) :=
  PortOrder.labelled g28 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests g1 g2 g29 g1) (PortOrder.four_bounds g1 g2 g29 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg29) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g28.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g29 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg28at34 : Universal (edge g28) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g28))).get ([a4] : List (PortOrder.Rule (edge g28))).get 34 17 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g28) 34 :=
  LeafCertificates.relabel g28 g28 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg28at34) (by decide)

def g32 : Edges 19 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (7,10), (11,0), (12,11), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g33 : Edges 14 := [(1,0), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9), (7,10), (11,7), (11,12), (11,13)]

def g34 : Edges 10 := [(1,0), (2,0), (3,2), (3,4), (3,5), (3,6), (7,3), (7,8), (7,9)]

def g34p3 : Rule (edge g34) :=
  labelled_rule g34 g26 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg26) (by exact @boundg17) (by decide) (by decide)

def g35 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (3,5), (3,6)]

theorem boundg35 : Universal (edge g35) 11 :=
  combine_pieces g35 g18 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @boundg18) (by exact @boundg8) (by decide) (by decide)

def g34p7 : Rule (edge g34) :=
  labelled_rule g34 g1 g35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg1) (by exact @boundg35) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 15 :=
  by_window ([g34p3, g34p7] : List (Rule (edge g34))).get 15 0 6 (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 16 :=
  combine_pieces g33 g34 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 6 (by exact @boundg34) (by exact @boundg5) (by decide) (by decide)

noncomputable def a5roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g32) :=
  PortOrder.labelled g32 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests g1 g2 g33 g1) (PortOrder.four_bounds g1 g2 g33 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg33) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g32.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g33 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg32at36 : Universal (edge g32) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g32))).get ([a5] : List (PortOrder.Rule (edge g32))).get 36 18 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g32) 36 :=
  LeafCertificates.relabel g32 g32 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg32at36) (by decide)

def g36 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (13,12), (14,13), (15,13)]

def g37 : Edges 11 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (8,7), (9,8), (10,8)]

def g38 : Edges 7 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3)]

def g39 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg38 : Universal (edge g38) 12 :=
  LeafCertificates.relabel g38 NearLeaf.g50 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @NearLeaf.boundg50) (by decide)

theorem boundg39 : Universal (edge g39) 5 :=
  LeafCertificates.relabel g39 NearLeaf.g142 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem boundg37 : Universal (edge g37) 12 :=
  combine_pieces g37 g38 g39 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 5 (by exact @boundg38) (by exact @boundg39) (by decide) (by decide)

noncomputable def a6roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g36) :=
  PortOrder.labelled g36 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g2 g37 g1) (PortOrder.four_bounds g1 g2 g37 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg37) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g36.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g37 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg36at30 : Universal (edge g36) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g36))).get ([a6] : List (PortOrder.Rule (edge g36))).get 30 15 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g36) 30 :=
  LeafCertificates.relabel g36 g36 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg36at30) (by decide)

def g40 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (12,13), (14,12), (15,14), (16,14)]

def g41 : Edges 12 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (7,8), (9,7), (10,9), (11,9)]

def g42 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg42 : Universal (edge g42) 6 :=
  LeafCertificates.relabel g42 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg41 : Universal (edge g41) 13 :=
  combine_pieces g41 g38 g42 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    12 6 (by exact @boundg38) (by exact @boundg42) (by decide) (by decide)

noncomputable def a7roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g40) :=
  PortOrder.labelled g40 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g2 g41 g1) (PortOrder.four_bounds g1 g2 g41 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg41) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g40.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g41 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg40at32 : Universal (edge g40) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g40))).get ([a7] : List (PortOrder.Rule (edge g40))).get 32 16 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g40) 32 :=
  LeafCertificates.relabel g40 g40 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg40at32) (by decide)

def g43 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g44 : Edges 13 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g45 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg45 : Universal (edge g45) 8 :=
  LeafCertificates.relabel g45 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg44 : Universal (edge g44) 15 :=
  combine_pieces g44 g38 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    12 8 (by exact @boundg38) (by exact @boundg45) (by decide) (by decide)

noncomputable def a8roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g43) :=
  PortOrder.labelled g43 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests g1 g2 g44 g1) (PortOrder.four_bounds g1 g2 g44 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg44) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g43.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g44 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg43at34 : Universal (edge g43) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g43))).get ([a8] : List (PortOrder.Rule (edge g43))).get 34 17 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g43) 34 :=
  LeafCertificates.relabel g43 g43 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg43at34) (by decide)

def g46 : Edges 19 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g47 : Edges 14 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (7,8), (7,9), (7,10), (11,7), (12,11), (13,11)]

def g48 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

theorem boundg48 : Universal (edge g48) 10 :=
  LeafCertificates.relabel g48 PortBatch.g843 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg47 : Universal (edge g47) 17 :=
  combine_pieces g47 g38 g48 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 10 (by exact @boundg38) (by exact @boundg48) (by decide) (by decide)

noncomputable def a9roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g46) :=
  PortOrder.labelled g46 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g1 g2 g47 g1) (PortOrder.four_bounds g1 g2 g47 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg47) (by exact @boundg1))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g46.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g47 g1) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg46at36 : Universal (edge g46) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g46))).get ([a9] : List (PortOrder.Rule (edge g46))).get 36 18 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g46) 36 :=
  LeafCertificates.relabel g46 g46 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg46at36) (by decide)

def g49 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (13,12), (13,14), (13,15)]

def g50 : Edges 11 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (8,7), (8,9), (8,10)]

theorem boundg50 : Universal (edge g50) 13 :=
  LeafCertificates.relabel g50 PureSites.g116 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @PureSites.boundg116) (by decide)

noncomputable def a10roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g49) :=
  PortOrder.labelled g49 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g2 g50 g1) (PortOrder.four_bounds g1 g2 g50 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg50) (by exact @boundg1))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g49.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g50 g1) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg49at30 : Universal (edge g49) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g49))).get ([a10] : List (PortOrder.Rule (edge g49))).get 30 15 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g49) 30 :=
  LeafCertificates.relabel g49 g49 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg49at30) (by decide)

def g51 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (12,13), (14,12), (14,15), (14,16)]

def g52 : Edges 12 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (7,8), (9,7), (9,10), (9,11)]

def g53 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg53 : Universal (edge g53) 7 :=
  LeafCertificates.relabel g53 PortPilot.g64 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg52 : Universal (edge g52) 14 :=
  combine_pieces g52 g38 g53 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    12 7 (by exact @boundg38) (by exact @boundg53) (by decide) (by decide)

noncomputable def a11roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g51) :=
  PortOrder.labelled g51 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g2 g52 g1) (PortOrder.four_bounds g1 g2 g52 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg52) (by exact @boundg1))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g51.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g52 g1) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg51at32 : Universal (edge g51) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g51))).get ([a11] : List (PortOrder.Rule (edge g51))).get 32 16 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g51) 32 :=
  LeafCertificates.relabel g51 g51 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg51at32) (by decide)

def g54 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g55 : Edges 13 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g56 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg56 : Universal (edge g56) 8 :=
  LeafCertificates.relabel g56 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg55 : Universal (edge g55) 15 :=
  combine_pieces g55 g38 g56 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    12 8 (by exact @boundg38) (by exact @boundg56) (by decide) (by decide)

noncomputable def a12roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g54) :=
  PortOrder.labelled g54 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests g1 g2 g55 g1) (PortOrder.four_bounds g1 g2 g55 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg55) (by exact @boundg1))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g54.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g55 g1) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg54at34 : Universal (edge g54) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g54))).get ([a12] : List (PortOrder.Rule (edge g54))).get 34 17 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g54) 34 :=
  LeafCertificates.relabel g54 g54 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg54at34) (by decide)

def g57 : Edges 19 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g58 : Edges 14 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (7,8), (7,9), (7,10), (11,7), (11,12), (11,13)]

def g59 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

theorem boundg59 : Universal (edge g59) 10 :=
  LeafCertificates.relabel g59 PendantCases.g648 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg58 : Universal (edge g58) 17 :=
  combine_pieces g58 g38 g59 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 10 (by exact @boundg38) (by exact @boundg59) (by decide) (by decide)

noncomputable def a13roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g57) :=
  PortOrder.labelled g57 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g1 g2 g58 g1) (PortOrder.four_bounds g1 g2 g58 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg58) (by exact @boundg1))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g57.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g58 g1) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg57at36 : Universal (edge g57) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g57))).get ([a13] : List (PortOrder.Rule (edge g57))).get 36 18 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g57) 36 :=
  LeafCertificates.relabel g57 g57 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg57at36) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow35
