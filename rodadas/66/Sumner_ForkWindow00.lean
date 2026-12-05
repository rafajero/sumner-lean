import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantCorners08
import Sumner_PilotChildren06
import Sumner_PilotChildren10
import Sumner_PilotChildren19
import Sumner_PilotChildren20
import Sumner_PilotChildren22
import Sumner_PilotChildren23
import Sumner_PilotChildren24
import Sumner_PilotChildren25
import Sumner_PortCases02
import Sumner_PortCases04
import Sumner_PortCases05
import Sumner_PortCases06
import Sumner_PortCases07
import Sumner_PortCases10
import Sumner_PortPilotPieces
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer03x02
import Sumner_PureSitesLayer03x04
import Sumner_PureSitesLayer04x01
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer07x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow00
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (12,11), (13,12), (14,13), (15,13)]

def g1 : Edges 0 := []

def g2 : Edges 4 := []

def g3 : Edges 10 := [(1,0), (2,3), (2,4), (5,0), (6,5), (7,6), (8,7), (9,7)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 4 :=
  LeafCertificates.relabel g2 DeferredCases.g17 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg17) (by decide)

def g4 : Edges 7 := [(1,0), (2,0), (3,2), (4,3), (5,4), (6,4)]

def g5 : Edges 3 := [(0,1), (0,2)]

theorem boundg4 : Universal (edge g4) 9 :=
  LeafCertificates.relabel g4 PureSites.g1385 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1385) (by decide)

theorem boundg5 : Universal (edge g5) 4 :=
  LeafCertificates.relabel g5 DeferredCases.g49 ([0, 1, 2]).get true (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg3 : Universal (edge g3) 11 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 4 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0)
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

def g6 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (12,11), (12,13), (14,12), (15,14), (16,14)]

def g7 : Edges 11 := [(1,0), (2,3), (2,4), (5,0), (6,5), (6,7), (8,6), (9,8), (10,8)]

def g8 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (5,3), (6,5), (7,5)]

def g9 : Edges 2 := []

def g10 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg9 : Universal (edge g9) 2 :=
  LeafCertificates.relabel g9 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg10 : Universal (edge g10) 5 :=
  LeafCertificates.relabel g10 PilotChildren.g854 ([3, 4, 0, 1, 2]).get false (by decide) (by decide) (by exact @PilotChildren.boundg854) (by decide)

def g8p5 : Rule (edge g8) :=
  labelled_rule g8 g9 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

def g11 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,4), (6,4)]

def g12 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg12 : Universal (edge g12) 4 :=
  LeafCertificates.relabel g12 PortPilot.g29 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g11p4 : Rule (edge g11) :=
  labelled_rule g11 g9 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg12) (by decide) (by decide)

def g13 : Edges 6 := [(1,0), (2,1), (2,3), (4,2), (5,4)]

theorem boundg13 : Universal (edge g13) 6 :=
  LeafCertificates.relabel g13 PilotChildren.g727 ([4, 0, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PilotChildren.boundg727) (by decide)

def g11p5 : Rule (edge g11) :=
  labelled_rule g11 g1 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg13) (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 8 :=
  by_window ([g11p4, g11p5] : List (Rule (edge g11))).get 8 0 4 (by decide) (by decide)

def g8p1 : Rule (edge g8) :=
  labelled_rule g8 g1 g11 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg11) (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 10 :=
  by_window ([g8p5, g8p1] : List (Rule (edge g8))).get 10 0 5 (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 12 :=
  combine_pieces g7 g8 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 4 (by exact @boundg8) (by exact @boundg5) (by decide) (by decide)

noncomputable def a1roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g6) :=
  PortOrder.labelled g6 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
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

def g14 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g15 : Edges 12 := [(1,0), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g16 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g17 : Edges 3 := [(1,0), (2,0)]

def g18 : Edges 5 := [(1,0), (2,0)]

theorem boundg17 : Universal (edge g17) 4 :=
  LeafCertificates.relabel g17 g5 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg5) (by decide)

theorem boundg18 : Universal (edge g18) 5 :=
  LeafCertificates.relabel g18 PilotChildren.g356 ([0, 3, 4, 1, 2]).get true (by decide) (by decide) (by exact @PilotChildren.boundg356) (by decide)

def g16p3 : Rule (edge g16) :=
  labelled_rule g16 g17 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg17) (by exact @boundg18) (by decide) (by decide)

def g19 : Edges 6 := [(1,0), (2,0), (3,2), (3,4), (3,5)]

theorem boundg19 : Universal (edge g19) 8 :=
  LeafCertificates.relabel g19 PilotChildren.g862 ([4, 5, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

def g16p6 : Rule (edge g16) :=
  labelled_rule g16 g9 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg9) (by exact @boundg19) (by decide) (by decide)

def g20 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,3), (7,6)]

def g21 : Edges 2 := [(1,0)]

theorem boundg21 : Universal (edge g21) 2 :=
  LeafCertificates.relabel g21 DeferredCases.g3 ([1, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

def g20p3 : Rule (edge g20) :=
  labelled_rule g20 g21 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg21) (by exact @boundg18) (by decide) (by decide)

def g22 : Edges 7 := [(1,0), (2,1), (2,3), (2,4), (5,2), (6,5)]

theorem boundg22 : Universal (edge g22) 9 :=
  LeafCertificates.relabel g22 PilotChildren.g724 ([5, 0, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PilotChildren.boundg724) (by decide)

def g20p1 : Rule (edge g20) :=
  labelled_rule g20 g1 g22 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg1) (by exact @boundg22) (by decide) (by decide)

def g23 : Edges 1 := []

theorem boundg23 : Universal (edge g23) 1 :=
  LeafCertificates.relabel g23 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

def g20p6 : Rule (edge g20) :=
  labelled_rule g20 g23 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0]).get
    1 8 (by exact @boundg23) (by exact @boundg19) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 10 :=
  by_window ([g20p3, g20p1, g20p6] : List (Rule (edge g20))).get 10 0 5 (by decide) (by decide)

def g16p7 : Rule (edge g16) :=
  labelled_rule g16 g1 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg20) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 12 :=
  by_window ([g16p3, g16p6, g16p7] : List (Rule (edge g16))).get 12 0 5 (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 13 :=
  combine_pieces g15 g16 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg16) (by exact @boundg5) (by decide) (by decide)

noncomputable def a2roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g14) :=
  PortOrder.labelled g14 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g1 g2 g15 g1) (PortOrder.four_bounds g1 g2 g15 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg15) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g14.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g15 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg14at34 : Universal (edge g14) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g14))).get ([a2] : List (PortOrder.Rule (edge g14))).get 34 17 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g14) 34 :=
  LeafCertificates.relabel g14 g14 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg14at34) (by decide)

def g24 : Edges 19 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (12,11), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g25 : Edges 13 := [(1,0), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (6,9), (10,6), (11,10), (12,10)]

def g26 : Edges 10 := [(1,0), (2,0), (3,2), (3,4), (3,5), (3,6), (7,3), (8,7), (9,7)]

def g27 : Edges 6 := [(1,0), (2,0)]

theorem boundg27 : Universal (edge g27) 6 :=
  LeafCertificates.relabel g27 DeferredCases.g48 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @DeferredCases.boundg48) (by decide)

def g26p3 : Rule (edge g26) :=
  labelled_rule g26 g17 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg17) (by exact @boundg27) (by decide) (by decide)

def g28 : Edges 7 := [(1,0), (2,0), (3,2), (3,4), (3,5), (3,6)]

theorem boundg28 : Universal (edge g28) 11 :=
  LeafCertificates.relabel g28 PilotChildren.g861 ([5, 6, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PilotChildren.boundg861) (by decide)

def g26p7 : Rule (edge g26) :=
  labelled_rule g26 g9 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 11 (by exact @boundg9) (by exact @boundg28) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 15 :=
  by_window ([g26p3, g26p7] : List (Rule (edge g26))).get 15 2 6 (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 15 :=
  combine_pieces g25 g26 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 4 (by exact @boundg26) (by exact @boundg5) (by decide) (by decide)

noncomputable def a3roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g24) :=
  PortOrder.labelled g24 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests g1 g2 g25 g1) (PortOrder.four_bounds g1 g2 g25 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg25) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g24.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g25 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg24at36 : Universal (edge g24) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g24))).get ([a3] : List (PortOrder.Rule (edge g24))).get 36 18 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g24) 36 :=
  LeafCertificates.relabel g24 g24 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg24at36) (by decide)

def g29 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (12,11), (13,12), (13,14), (13,15)]

def g30 : Edges 10 := [(1,0), (2,3), (2,4), (5,0), (6,5), (7,6), (7,8), (7,9)]

def g31 : Edges 7 := [(1,0), (2,0), (3,2), (4,3), (4,5), (4,6)]

theorem boundg31 : Universal (edge g31) 10 :=
  LeafCertificates.relabel g31 PureSites.g1337 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1337) (by decide)

theorem boundg30 : Universal (edge g30) 11 :=
  combine_pieces g30 g31 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 4 (by exact @boundg31) (by exact @boundg5) (by decide) (by decide)

noncomputable def a4roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g29) :=
  PortOrder.labelled g29 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0)
    (PortOrder.forests g1 g2 g30 g1) (PortOrder.four_bounds g1 g2 g30 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg30) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g29.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g30 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg29at30 : Universal (edge g29) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g29))).get ([a4] : List (PortOrder.Rule (edge g29))).get 30 15 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g29) 30 :=
  LeafCertificates.relabel g29 g29 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg29at30) (by decide)

def g32 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (12,11), (12,13), (14,12), (14,15), (14,16)]

def g33 : Edges 11 := [(1,0), (2,3), (2,4), (5,0), (6,5), (6,7), (8,6), (8,9), (8,10)]

def g34 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (5,3), (5,6), (5,7)]

def g35 : Edges 7 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg35 : Universal (edge g35) 7 :=
  LeafCertificates.relabel g35 SingleBranchCases.c2f47caf7cc521968 ([0, 1, 4, 5, 6, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.c7510264fea5dbd70) (by decide)

def g34p5 : Rule (edge g34) :=
  labelled_rule g34 g1 g35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg35) (by decide) (by decide)

def g36 : Edges 4 := [(1,0), (2,0)]

theorem boundg36 : Universal (edge g36) 4 :=
  LeafCertificates.relabel g36 DeferredCases.g56 ([1, 2, 3, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg56) (by decide)

def g34p3 : Rule (edge g34) :=
  labelled_rule g34 g5 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg5) (by exact @boundg36) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 11 :=
  by_window ([g34p5, g34p3] : List (Rule (edge g34))).get 11 0 4 (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 12 :=
  combine_pieces g33 g34 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg34) (by exact @boundg5) (by decide) (by decide)

noncomputable def a5roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g32) :=
  PortOrder.labelled g32 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g1 g2 g33 g1) (PortOrder.four_bounds g1 g2 g33 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg33) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g32.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g33 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg32at32 : Universal (edge g32) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g32))).get ([a5] : List (PortOrder.Rule (edge g32))).get 32 16 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g32) 32 :=
  LeafCertificates.relabel g32 g32 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg32at32) (by decide)

def g37 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g38 : Edges 12 := [(1,0), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g39 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g40 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (3,5)]

theorem boundg40 : Universal (edge g40) 8 :=
  LeafCertificates.relabel g40 SingleBranchCases.c851ea67f6066d784 ([0, 1, 4, 5, 6, 7, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.c8516f48ec7bd556e) (by decide)

def g39p6 : Rule (edge g39) :=
  labelled_rule g39 g1 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg40) (by decide) (by decide)

def g39p3 : Rule (edge g39) :=
  labelled_rule g39 g5 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg5) (by exact @boundg18) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 12 :=
  by_window ([g39p6, g39p3] : List (Rule (edge g39))).get 12 0 5 (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 13 :=
  combine_pieces g38 g39 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg39) (by exact @boundg5) (by decide) (by decide)

noncomputable def a6roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g37) :=
  PortOrder.labelled g37 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g1 g2 g38 g1) (PortOrder.four_bounds g1 g2 g38 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg38) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g37.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g38 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg37at34 : Universal (edge g37) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g37))).get ([a6] : List (PortOrder.Rule (edge g37))).get 34 17 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g37) 34 :=
  LeafCertificates.relabel g37 g37 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg37at34) (by decide)

def g41 : Edges 19 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (12,11), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g42 : Edges 13 := [(1,0), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (6,9), (10,6), (10,11), (10,12)]

def g43 : Edges 10 := [(1,0), (2,0), (3,2), (3,4), (3,5), (3,6), (7,3), (7,8), (7,9)]

def g43p3 : Rule (edge g43) :=
  labelled_rule g43 g5 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg5) (by exact @boundg27) (by decide) (by decide)

def g44 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (3,5), (3,6)]

theorem boundg44 : Universal (edge g44) 11 :=
  combine_pieces g44 g28 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @boundg28) (by exact @boundg9) (by decide) (by decide)

def g43p7 : Rule (edge g43) :=
  labelled_rule g43 g1 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg1) (by exact @boundg44) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 15 :=
  by_window ([g43p3, g43p7] : List (Rule (edge g43))).get 15 0 6 (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 15 :=
  combine_pieces g42 g43 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 4 (by exact @boundg43) (by exact @boundg5) (by decide) (by decide)

noncomputable def a7roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g41) :=
  PortOrder.labelled g41 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests g1 g2 g42 g1) (PortOrder.four_bounds g1 g2 g42 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg42) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g41.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g42 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg41at36 : Universal (edge g41) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g41))).get ([a7] : List (PortOrder.Rule (edge g41))).get 36 18 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g41) 36 :=
  LeafCertificates.relabel g41 g41 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg41at36) (by decide)

def g45 : Edges 16 := [(0,8), (1,0), (1,2), (2,5), (2,6), (2,7), (3,2), (4,2), (8,9), (8,10), (8,11), (12,0), (13,12), (14,13), (15,13)]

def g46 : Edges 11 := [(0,1), (1,4), (1,5), (1,6), (2,1), (3,1), (8,7), (9,8), (10,8)]

def g47 : Edges 4 := [(0,1), (0,2), (0,3)]

def g48 : Edges 7 := [(0,1), (1,4), (1,5), (1,6), (2,1), (3,1)]

def g49 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg48 : Universal (edge g48) 11 :=
  LeafCertificates.relabel g48 PendantCorners08.g87 ([2, 1, 5, 6, 0, 3, 4]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg87) (by decide)

theorem boundg49 : Universal (edge g49) 5 :=
  LeafCertificates.relabel g49 NearLeaf.g142 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem boundg46 : Universal (edge g46) 12 :=
  combine_pieces g46 g48 g49 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 5 (by exact @boundg48) (by exact @boundg49) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 6 :=
  LeafCertificates.relabel g47 DeferredCases.g6 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

def g45p0 : Rule (edge g45) :=
  labelled_rule g45 g46 g47 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 6 (by exact @boundg46) (by exact @boundg47) (by decide) (by decide)

def g50 : Edges 15 := [(0,7), (1,4), (1,5), (1,6), (2,1), (3,1), (7,8), (7,9), (7,10), (11,0), (12,11), (13,12), (14,12)]

def g51 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,5), (7,6), (8,6)]

def g52 : Edges 6 := [(0,3), (0,4), (0,5), (1,0), (2,0)]

def g53 : Edges 6 := [(0,1), (1,2), (1,3), (1,4), (5,0)]

theorem boundg53 : Universal (edge g53) 8 :=
  LeafCertificates.relabel g53 PortBatch.g119 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

def g51p6 : Rule (edge g51) :=
  labelled_rule g51 g9 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg9) (by exact @boundg53) (by decide) (by decide)

def g54 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,5), (7,6)]

def g55 : Edges 4 := [(1,0), (2,1), (3,2)]

def g56 : Edges 3 := []

theorem boundg55 : Universal (edge g55) 4 :=
  LeafCertificates.relabel g55 PortPilot.g12 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

theorem boundg56 : Universal (edge g56) 3 :=
  LeafCertificates.relabel g56 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

def g54p1 : Rule (edge g54) :=
  labelled_rule g54 g55 g56 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg55) (by exact @boundg56) (by decide) (by decide)

def g57 : Edges 3 := [(1,0), (2,1)]

theorem boundg57 : Universal (edge g57) 3 :=
  LeafCertificates.relabel g57 NearLeaf.g28 ([2, 0, 1]).get false (by decide) (by decide) (by exact @NearLeaf.boundg28) (by decide)

def g54p0 : Rule (edge g54) :=
  labelled_rule g54 g57 g47 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    3 6 (by exact @boundg57) (by exact @boundg47) (by decide) (by decide)

def g58 : Edges 5 := [(0,1), (1,2), (1,3), (1,4)]

theorem boundg58 : Universal (edge g58) 7 :=
  LeafCertificates.relabel g58 DeferredCases.g38 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @DeferredCases.boundg38) (by decide)

def g54p5 : Rule (edge g54) :=
  labelled_rule g54 g21 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 7 (by exact @boundg21) (by exact @boundg58) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 10 :=
  by_window ([g54p1, g54p0, g54p5] : List (Rule (edge g54))).get 10 2 3 (by decide) (by decide)

def g51p7 : Rule (edge g51) :=
  labelled_rule g51 g1 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg54) (by decide) (by decide)

def g51p0 : Rule (edge g51) :=
  labelled_rule g51 g49 g47 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 6 (by exact @boundg49) (by exact @boundg47) (by decide) (by decide)

def g51p5 : Rule (edge g51) :=
  labelled_rule g51 g17 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg17) (by exact @boundg58) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 12 :=
  by_window ([g51p6, g51p7, g51p0, g51p5] : List (Rule (edge g51))).get 12 0 6 (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 9 :=
  LeafCertificates.relabel g52 PortBatch.g379 ([1, 4, 5, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg50 : Universal (edge g50) 18 :=
  combine_pieces g50 g51 g52 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 9 (by exact @boundg51) (by exact @boundg52) (by decide) (by decide)

def g45p1 : Rule (edge g45) :=
  labelled_rule g45 g1 g50 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg1) (by exact @boundg50) (by decide) (by decide)

theorem targetg45at30 : Universal (edge g45) 30 :=
  by_window ([g45p0, g45p1] : List (Rule (edge g45))).get 30 0 6 (by decide) (by decide)

theorem case8 : Universal (edge g45) 30 :=
  LeafCertificates.relabel g45 g45 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg45at30) (by decide)

def g59 : Edges 17 := [(0,8), (1,0), (1,2), (2,5), (2,6), (2,7), (3,2), (4,2), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g60 : Edges 12 := [(0,1), (1,4), (1,5), (1,6), (2,1), (3,1), (7,8), (9,7), (10,9), (11,9)]

theorem boundg60 : Universal (edge g60) 13 :=
  LeafCertificates.relabel g60 SingleBranchCases.ccc80e5f66e4de16b ([7, 6, 8, 9, 5, 10, 11, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @SingleBranchCases.c8c023cea81e09edb) (by decide)

def g59p0 : Rule (edge g59) :=
  labelled_rule g59 g60 g47 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 6 (by exact @boundg60) (by exact @boundg47) (by decide) (by decide)

def g61 : Edges 16 := [(0,7), (1,4), (1,5), (1,6), (2,1), (3,1), (7,8), (7,9), (7,10), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g62 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g63 : Edges 6 := [(0,1), (1,2), (1,3), (1,4)]

theorem boundg63 : Universal (edge g63) 7 :=
  LeafCertificates.relabel g63 DeferredCases.g37 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @DeferredCases.boundg37) (by decide)

def g62p5 : Rule (edge g62) :=
  labelled_rule g62 g17 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg17) (by exact @boundg63) (by decide) (by decide)

def g64 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6)]

theorem boundg64 : Universal (edge g64) 10 :=
  LeafCertificates.relabel g64 PureSites.g1860 ([2, 3, 4, 5, 6, 1, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg1860) (by decide)

def g62p7 : Rule (edge g62) :=
  labelled_rule g62 g9 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg9) (by exact @boundg64) (by decide) (by decide)

def g65 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6), (7,5), (8,7)]

def g66 : Edges 5 := [(1,0), (1,2), (3,1), (4,3)]

theorem boundg66 : Universal (edge g66) 6 :=
  LeafCertificates.relabel g66 PortBatch.g245 ([2, 1, 3, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

def g65p1 : Rule (edge g65) :=
  labelled_rule g65 g66 g56 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 3 (by exact @boundg66) (by exact @boundg56) (by decide) (by decide)

def g65p5 : Rule (edge g65) :=
  labelled_rule g65 g21 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1]).get
    2 7 (by exact @boundg21) (by exact @boundg63) (by decide) (by decide)

def g67 : Edges 4 := [(0,1), (2,0), (3,2)]

theorem boundg67 : Universal (edge g67) 4 :=
  LeafCertificates.relabel g67 g55 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg55) (by decide)

def g65p0 : Rule (edge g65) :=
  labelled_rule g65 g67 g47 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 6 (by exact @boundg67) (by exact @boundg47) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 12 :=
  by_window ([g65p1, g65p5, g65p0] : List (Rule (edge g65))).get 12 2 3 (by decide) (by decide)

def g62p8 : Rule (edge g62) :=
  labelled_rule g62 g1 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 12 (by exact @boundg1) (by exact @boundg65) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 14 :=
  by_window ([g62p5, g62p7, g62p8] : List (Rule (edge g62))).get 14 0 7 (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 19 :=
  combine_pieces g61 g62 g52 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 9 (by exact @boundg62) (by exact @boundg52) (by decide) (by decide)

def g59p1 : Rule (edge g59) :=
  labelled_rule g59 g1 g61 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @boundg1) (by exact @boundg61) (by decide) (by decide)

theorem targetg59at32 : Universal (edge g59) 32 :=
  by_window ([g59p0, g59p1] : List (Rule (edge g59))).get 32 0 6 (by decide) (by decide)

theorem case9 : Universal (edge g59) 32 :=
  LeafCertificates.relabel g59 g59 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg59at32) (by decide)

def g68 : Edges 16 := [(0,8), (1,0), (1,2), (2,5), (2,6), (2,7), (3,2), (4,2), (8,9), (8,10), (8,11), (12,0), (13,12), (13,14), (13,15)]

def g69 : Edges 10 := [(0,1), (0,6), (2,0), (3,2), (4,2), (5,2), (6,7), (8,7), (9,7)]

def g70 : Edges 6 := [(0,1), (0,2), (2,3), (4,3), (5,3)]

theorem boundg70 : Universal (edge g70) 8 :=
  LeafCertificates.relabel g70 g19 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg19) (by decide)

def g69p2 : Rule (edge g69) :=
  labelled_rule g69 g56 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @boundg56) (by exact @boundg70) (by decide) (by decide)

def g71 : Edges 4 := [(1,0), (2,0), (3,0)]

def g72 : Edges 5 := [(1,2), (3,2), (4,2)]

theorem boundg71 : Universal (edge g71) 6 :=
  LeafCertificates.relabel g71 g47 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg47) (by decide)

theorem boundg72 : Universal (edge g72) 6 :=
  LeafCertificates.relabel g72 DeferredCases.g5 ([4, 1, 0, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg5) (by decide)

def g69p0 : Rule (edge g69) :=
  labelled_rule g69 g71 g72 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 6 (by exact @boundg71) (by exact @boundg72) (by decide) (by decide)

def g73 : Edges 6 := [(0,1), (2,0), (3,2), (4,2), (5,2)]

theorem boundg73 : Universal (edge g73) 8 :=
  LeafCertificates.relabel g73 g53 ([0, 5, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg53) (by decide)

def g69p6 : Rule (edge g69) :=
  labelled_rule g69 g73 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    8 4 (by exact @boundg73) (by exact @boundg17) (by decide) (by decide)

theorem boundg69 : Universal (edge g69) 14 :=
  by_window ([g69p2, g69p0, g69p6] : List (Rule (edge g69))).get 14 3 4 (by decide) (by decide)

def fixed10labels : Fin 16 → (Option (Fin 10) ⊕ Fin 2) ⊕ Fin 3 := ([.inl (.inl (some 0)), .inl (.inl (some 1)), .inl (.inl none), .inl (.inr 0), .inl (.inr 1), .inr 0, .inr 1, .inr 2, .inl (.inl (some 2)), .inl (.inl (some 3)), .inl (.inl (some 4)), .inl (.inl (some 5)), .inl (.inl (some 6)), .inl (.inl (some 7)), .inl (.inl (some 8)), .inl (.inl (some 9))]).get

def g74 : Edges 13 := [(0,2), (0,11), (0,12), (1,2), (1,7), (3,1), (4,3), (5,3), (6,3), (7,8), (9,8), (10,8)]

def g75 : Edges 12 := [(0,1), (0,6), (2,0), (3,2), (4,2), (5,2), (6,7), (8,7), (9,7)]

theorem boundg75 : Universal (edge g75) 14 :=
  combine_pieces g75 g69 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1]).get
    14 2 (by exact @boundg69) (by exact @boundg9) (by decide) (by decide)

def g74p0 : Rule (edge g74) :=
  labelled_rule g74 g1 g75 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg1) (by exact @boundg75) (by decide) (by decide)

def g76 : Edges 8 := [(0,1), (0,6), (0,7), (2,3), (4,3), (5,3)]

theorem boundg76 : Universal (edge g76) 10 :=
  LeafCertificates.relabel g76 PureSites.g1989 ([1, 0, 4, 5, 6, 7, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg1989) (by decide)

def g74p1 : Rule (edge g74) :=
  labelled_rule g74 g71 g76 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    6 10 (by exact @boundg71) (by exact @boundg76) (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 20 :=
  by_window ([g74p0, g74p1] : List (Rule (edge g74))).get 20 0 10 (by decide) (by decide)

theorem fixed10short : Universal (PendantPivot.Forward (edge g69) {1} 2) 25 :=
  SingleCatalog.placed _ g74 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get) ([11, 12]).get) false (by decide) (by decide) (by exact @boundg74) (by decide)

theorem fixed10 : Universal (edge g68) 30 := by
  intro V _ R ht room
  apply SingleCatalog.finite_family g68 g69 {1} fixed10labels true (by decide) (by decide) _ R ht room
  intro U _ S hs size
  exact PendantPivot.at_counts (a:=3) (t:=2) (extra:=1) (edge g69) {1} (by exact @boundg69)
    (by decide) (by decide) (fun _ => by exact @fixed10short) (fun _ => by decide) S hs (by rw [Fintype.card_fin]; exact size)

theorem case10 : Universal (edge g68) 30 :=
  LeafCertificates.relabel g68 g68 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @fixed10) (by decide)

def g77 : Edges 17 := [(0,8), (1,0), (1,2), (2,5), (2,6), (2,7), (3,2), (4,2), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g78 : Edges 11 := [(0,1), (0,6), (2,0), (3,2), (4,2), (5,2), (6,8), (7,6), (9,8), (10,8)]

def g79 : Edges 10 := [(0,1), (0,6), (2,0), (3,2), (4,2), (5,2), (7,6)]

theorem boundg79 : Universal (edge g79) 11 :=
  LeafCertificates.relabel g79 SingleBranchCases.c20be74cd0b2a2066 ([1, 2, 5, 6, 7, 8, 0, 9, 3, 4]).get true (by decide) (by decide) (by exact @SingleBranchCases.cab5d5cf72e2ebf6f) (by decide)

def g78p8 : Rule (edge g78) :=
  labelled_rule g78 g79 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9]).get
    11 0 (by exact @boundg79) (by exact @boundg1) (by decide) (by decide)

def g80 : Edges 7 := [(0,1), (2,0), (3,2), (4,2), (5,2)]

theorem boundg80 : Universal (edge g80) 8 :=
  LeafCertificates.relabel g80 PortBatch.g304 ([0, 5, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

def g78p6 : Rule (edge g78) :=
  labelled_rule g78 g80 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    8 4 (by exact @boundg80) (by exact @boundg17) (by decide) (by decide)

def g81 : Edges 6 := [(1,3), (2,1), (4,3), (5,3)]

theorem boundg81 : Universal (edge g81) 7 :=
  LeafCertificates.relabel g81 PilotChildren.g222 ([5, 0, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PilotChildren.boundg222) (by decide)

def g78p0 : Rule (edge g78) :=
  labelled_rule g78 g71 g81 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 7 (by exact @boundg71) (by exact @boundg81) (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 15 :=
  by_window ([g78p8, g78p6, g78p0] : List (Rule (edge g78))).get 15 6 0 (by decide) (by decide)

def fixed11labels : Fin 17 → (Option (Fin 11) ⊕ Fin 2) ⊕ Fin 3 := ([.inl (.inl (some 0)), .inl (.inl (some 1)), .inl (.inl none), .inl (.inr 0), .inl (.inr 1), .inr 0, .inr 1, .inr 2, .inl (.inl (some 2)), .inl (.inl (some 3)), .inl (.inl (some 4)), .inl (.inl (some 5)), .inl (.inl (some 6)), .inl (.inl (some 7)), .inl (.inl (some 8)), .inl (.inl (some 9)), .inl (.inl (some 10))]).get

def g82 : Edges 14 := [(0,2), (0,12), (0,13), (1,2), (1,7), (3,1), (4,3), (5,3), (6,3), (7,9), (8,7), (10,9), (11,9)]

def g83 : Edges 13 := [(0,1), (0,6), (2,0), (3,2), (4,2), (5,2), (6,8), (7,6), (9,8), (10,8)]

theorem boundg83 : Universal (edge g83) 15 :=
  combine_pieces g83 g78 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1]).get
    15 2 (by exact @boundg78) (by exact @boundg9) (by decide) (by decide)

def g82p0 : Rule (edge g82) :=
  labelled_rule g82 g1 g83 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg1) (by exact @boundg83) (by decide) (by decide)

def g84 : Edges 9 := [(0,1), (0,7), (0,8), (2,4), (3,2), (5,4), (6,4)]

theorem boundg84 : Universal (edge g84) 11 :=
  LeafCertificates.relabel g84 PureSites.g1363 ([6, 5, 1, 0, 2, 3, 4, 7, 8]).get true (by decide) (by decide) (by exact @PureSites.boundg1363) (by decide)

def g82p1 : Rule (edge g82) :=
  labelled_rule g82 g71 g84 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    6 11 (by exact @boundg71) (by exact @boundg84) (by decide) (by decide)

theorem targetg82at27 : Universal (edge g82) 27 :=
  by_window ([g82p0, g82p1] : List (Rule (edge g82))).get 27 0 11 (by decide) (by decide)

theorem fixed11short : Universal (PendantPivot.Forward (edge g78) {1} 2) 27 :=
  SingleCatalog.placed _ g82 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([12, 13]).get) false (by decide) (by decide) (by exact @targetg82at27) (by decide)

theorem fixed11 : Universal (edge g77) 32 := by
  intro V _ R ht room
  apply SingleCatalog.finite_family g77 g78 {1} fixed11labels true (by decide) (by decide) _ R ht room
  intro U _ S hs size
  exact PendantPivot.at_counts (a:=3) (t:=2) (extra:=1) (edge g78) {1} (by exact @boundg78)
    (by decide) (by decide) (fun _ => by exact @fixed11short) (fun _ => by decide) S hs (by rw [Fintype.card_fin]; exact size)

theorem case11 : Universal (edge g77) 32 :=
  LeafCertificates.relabel g77 g77 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @fixed11) (by decide)

def g85 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (13,12), (14,13), (15,13)]

def g86 : Edges 12 := [(0,1), (0,4), (4,5), (4,6), (4,7), (8,0), (9,8), (10,9), (11,9)]

def g87 : Edges 10 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7), (9,7)]

def g88 : Edges 6 := [(0,1), (2,0), (3,2), (4,3), (5,3)]

theorem boundg88 : Universal (edge g88) 7 :=
  LeafCertificates.relabel g88 PortBatch.g584 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

def g87p2 : Rule (edge g87) :=
  labelled_rule g87 g88 g56 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 3 (by exact @boundg88) (by exact @boundg56) (by decide) (by decide)

def g89 : Edges 5 := [(1,2), (1,3), (1,4)]

theorem boundg89 : Universal (edge g89) 6 :=
  LeafCertificates.relabel g89 g72 ([0, 2, 1, 3, 4]).get true (by decide) (by decide) (by exact @boundg72) (by decide)

def g87p0 : Rule (edge g87) :=
  labelled_rule g87 g49 g89 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 6 (by exact @boundg49) (by exact @boundg89) (by decide) (by decide)

def g90 : Edges 6 := [(0,1), (0,2), (2,3), (2,4), (2,5)]

theorem boundg90 : Universal (edge g90) 8 :=
  LeafCertificates.relabel g90 PilotChildren.g773 ([4, 5, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg773) (by decide)

def g87p6 : Rule (edge g87) :=
  labelled_rule g87 g17 g90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg17) (by exact @boundg90) (by decide) (by decide)

theorem boundg87 : Universal (edge g87) 13 :=
  by_window ([g87p2, g87p0, g87p6] : List (Rule (edge g87))).get 13 4 3 (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 13 :=
  combine_pieces g86 g87 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg87) (by exact @boundg9) (by decide) (by decide)

def g85p2 : Rule (edge g85) :=
  labelled_rule g85 g56 g86 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 13 (by exact @boundg56) (by exact @boundg86) (by decide) (by decide)

def g91 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,0), (9,8), (10,9), (11,9)]

def g92 : Edges 8 := [(0,1), (4,0), (5,4), (6,5), (7,5)]

theorem boundg92 : Universal (edge g92) 8 :=
  combine_pieces g92 g88 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 2 (by exact @boundg88) (by exact @boundg9) (by decide) (by decide)

def g91p2 : Rule (edge g91) :=
  labelled_rule g91 g56 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @boundg56) (by exact @boundg92) (by decide) (by decide)

def g93 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2), (7,0), (8,7), (9,8), (10,8)]

noncomputable def middle0grade : Fin 11 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g93) 15 4 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g93) middle0grade 15 4 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,false,0), (8,7,false,0), (9,8,false,0), (10,8,false,0), (5,2,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g93) (edge g23) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g93p2 : Rule (edge g93) :=
  labelled_rule g93 g9 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 8 (by exact @boundg9) (by exact @boundg92) (by decide) (by decide)

def g94 : Edges 10 := [(1,2), (1,3), (4,1), (5,1), (6,0), (7,6), (8,7), (9,7)]

theorem boundg94 : Universal (edge g94) 11 :=
  LeafCertificates.relabel g94 PureSites.g918 ([4, 6, 5, 7, 8, 9, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg918) (by decide)

def g93p1 : Rule (edge g93) :=
  labelled_rule g93 g94 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg94) (by exact @boundg1) (by decide) (by decide)

def g95 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2), (7,0), (8,7), (9,8)]

noncomputable def middle1grade : Fin 10 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g95) 13 4 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g95) middle1grade 13 4 6 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,false,0), (8,7,false,0), (9,8,false,0), (5,2,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g95) (edge g23) middle1grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g96 : Edges 9 := [(1,2), (1,3), (4,1), (5,1), (6,0), (7,6), (8,7)]

theorem boundg96 : Universal (edge g96) 9 :=
  LeafCertificates.relabel g96 PortBatch.g89 ([2, 3, 4, 5, 6, 7, 1, 0, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg89) (by decide)

def g95p1 : Rule (edge g95) :=
  labelled_rule g95 g96 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg96) (by exact @boundg1) (by decide) (by decide)

def g97 : Edges 7 := [(0,1), (4,0), (5,4), (6,5)]

theorem boundg97 : Universal (edge g97) 7 :=
  LeafCertificates.relabel g97 PilotChildren.g966 ([1, 4, 2, 3, 0, 5, 6]).get false (by decide) (by decide) (by exact @PilotChildren.boundg966) (by decide)

def g95p2 : Rule (edge g95) :=
  labelled_rule g95 g9 g97 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 7 (by exact @boundg9) (by exact @boundg97) (by decide) (by decide)

def g98 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2), (7,0)]

theorem boundg98 : Universal (edge g98) 11 :=
  LeafCertificates.relabel g98 PortBatch.g408 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg408) (by decide)

def g95p8 : Rule (edge g95) :=
  labelled_rule g95 g23 g98 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0]).get
    1 11 (by exact @boundg23) (by exact @boundg98) (by decide) (by decide)

def g99 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2), (7,0), (8,7)]

def g100 : Edges 6 := [(0,1), (4,0), (5,4)]

theorem boundg100 : Universal (edge g100) 6 :=
  LeafCertificates.relabel g100 PortPilot.g18 ([1, 4, 2, 3, 0, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg18) (by decide)

def g99p2 : Rule (edge g99) :=
  labelled_rule g99 g9 g100 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @boundg9) (by exact @boundg100) (by decide) (by decide)

def g101 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,0), (7,6)]

noncomputable def middle2grade : Fin 8 → ℕ := ([0, 0, 5, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g101) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g101) middle2grade 11 4 5 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (6,0,false,0), (7,6,false,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g101) (edge g23) middle2grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g102 : Edges 7 := [(1,2), (1,3), (4,1), (5,0), (6,5)]

theorem boundg102 : Universal (edge g102) 7 :=
  LeafCertificates.relabel g102 PortBatch.g103 ([1, 2, 3, 4, 5, 0, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg103) (by decide)

def g101p1 : Rule (edge g101) :=
  labelled_rule g101 g102 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg102) (by exact @boundg1) (by decide) (by decide)

def g101p2 : Rule (edge g101) :=
  labelled_rule g101 g23 g100 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg23) (by exact @boundg100) (by decide) (by decide)

def g103 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,0)]

theorem boundg103 : Universal (edge g103) 9 :=
  LeafCertificates.relabel g103 PortBatch.g392 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg392) (by decide)

def g101p7 : Rule (edge g101) :=
  labelled_rule g101 g1 g103 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ())]).get
    0 9 (by exact @boundg1) (by exact @boundg103) (by decide) (by decide)

theorem boundg101 : Universal (edge g101) 11 :=
  ScoreSeed.by_scores ([g101p1, g101p2, g101p7] : List (Rule (edge g101))).get 11 4 5 (by decide) middle2

def g99p5 : Rule (edge g99) :=
  labelled_rule g99 g1 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg1) (by exact @boundg101) (by decide) (by decide)

def g104 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2)]

theorem boundg104 : Universal (edge g104) 10 :=
  LeafCertificates.relabel g104 PureSites.g778 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg778) (by decide)

def g99p7 : Rule (edge g99) :=
  labelled_rule g99 g23 g104 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0]).get
    1 10 (by exact @boundg23) (by exact @boundg104) (by decide) (by decide)

theorem boundg99 : Universal (edge g99) 12 :=
  by_window ([g99p2, g99p5, g99p7] : List (Rule (edge g99))).get 12 0 6 (by decide) (by decide)

def g95p9 : Rule (edge g95) :=
  labelled_rule g95 g1 g99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ())]).get
    0 12 (by exact @boundg1) (by exact @boundg99) (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 13 :=
  ScoreSeed.by_scores ([g95p1, g95p2, g95p8, g95p9] : List (Rule (edge g95))).get 13 4 6 (by decide) middle1

def g93p9 : Rule (edge g93) :=
  labelled_rule g93 g1 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 13 (by exact @boundg1) (by exact @boundg95) (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 15 :=
  ScoreSeed.by_scores ([g93p2, g93p1, g93p9] : List (Rule (edge g93))).get 15 4 7 (by decide) middle0

def g91p5 : Rule (edge g91) :=
  labelled_rule g91 g1 g93 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg1) (by exact @boundg93) (by decide) (by decide)

def g105 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,0)]

theorem boundg105 : Universal (edge g105) 14 :=
  LeafCertificates.relabel g105 PendantCorners08.g83 ([5, 0, 1, 3, 4, 2, 7, 8, 6]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg83) (by decide)

def g91p9 : Rule (edge g91) :=
  labelled_rule g91 g9 g105 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1]).get
    2 14 (by exact @boundg9) (by exact @boundg105) (by decide) (by decide)

theorem boundg91 : Universal (edge g91) 17 :=
  by_window ([g91p2, g91p5, g91p9] : List (Rule (edge g91))).get 17 0 8 (by decide) (by decide)

def g85p8 : Rule (edge g85) :=
  labelled_rule g85 g91 g56 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @boundg91) (by exact @boundg56) (by decide) (by decide)

theorem targetg85at30 : Universal (edge g85) 30 :=
  by_window ([g85p2, g85p8] : List (Rule (edge g85))).get 30 3 3 (by decide) (by decide)

theorem case12 : Universal (edge g85) 30 :=
  LeafCertificates.relabel g85 g85 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg85at30) (by decide)

def g106 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (13,12), (13,14), (13,15)]

def g107 : Edges 4 := [(1,0), (1,2), (1,3)]

def g108 : Edges 11 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1), (7,8), (7,9), (7,10)]

theorem boundg107 : Universal (edge g107) 6 :=
  LeafCertificates.relabel g107 g71 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg71) (by decide)

theorem boundg108 : Universal (edge g108) 13 :=
  LeafCertificates.relabel g108 SingleBranchCases.ce8d6ecdbb0f84d3f ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @SingleBranchCases.c879a72a007ccf1db) (by decide)

def g106p0 : Rule (edge g106) :=
  labelled_rule g106 g107 g108 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg107) (by exact @boundg108) (by decide) (by decide)

def g109 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,0), (9,8), (9,10), (9,11)]

def g110 : Edges 8 := [(0,1), (4,0), (5,4), (5,6), (5,7)]

def g111 : Edges 6 := [(0,1), (2,0), (3,2), (3,4), (3,5)]

theorem boundg111 : Universal (edge g111) 8 :=
  LeafCertificates.relabel g111 PilotChildren.g906 ([4, 5, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg906) (by decide)

theorem boundg110 : Universal (edge g110) 8 :=
  combine_pieces g110 g111 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg111) (by exact @boundg9) (by decide) (by decide)

def g109p2 : Rule (edge g109) :=
  labelled_rule g109 g56 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @boundg56) (by exact @boundg110) (by decide) (by decide)

def g112 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,0)]

theorem boundg112 : Universal (edge g112) 14 :=
  combine_pieces g112 g105 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    14 2 (by exact @boundg105) (by exact @boundg9) (by decide) (by decide)

def g109p9 : Rule (edge g109) :=
  labelled_rule g109 g1 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg1) (by exact @boundg112) (by decide) (by decide)

theorem boundg109 : Universal (edge g109) 17 :=
  by_window ([g109p2, g109p9] : List (Rule (edge g109))).get 17 0 8 (by decide) (by decide)

def g106p8 : Rule (edge g106) :=
  labelled_rule g106 g109 g56 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @boundg109) (by exact @boundg56) (by decide) (by decide)

theorem targetg106at30 : Universal (edge g106) 30 :=
  by_window ([g106p0, g106p8] : List (Rule (edge g106))).get 30 6 3 (by decide) (by decide)

theorem case13 : Universal (edge g106) 30 :=
  LeafCertificates.relabel g106 g106 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg106at30) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow00
