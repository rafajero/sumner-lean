import Sumner_EqualScore
import Sumner_LeafTrials
import Sumner_NearPieces
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer04x02
import Sumner_PendantPiecesLayer06x02
import Sumner_PendantPiecesLayer09x02
import Sumner_PilotChildren05
import Sumner_PilotChildren06
import Sumner_PilotChildren10
import Sumner_PilotChildren19
import Sumner_PilotChildren22
import Sumner_PilotChildren23
import Sumner_PilotChildren24
import Sumner_PortCases01
import Sumner_PortCases04
import Sumner_PortCases08
import Sumner_PortCases09
import Sumner_PortCases10
import Sumner_PortCases14
import Sumner_PortCases15
import Sumner_PortPilotPieces
import Sumner_PureSitesLayer03x04
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer05x02
import Sumner_PureSitesLayer08x01
import Sumner_PureSitesLayer09x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow17
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g1 : Edges 0 := []

def g2 : Edges 4 := [(1,0), (2,1), (3,0)]

def g3 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 4 :=
  LeafCertificates.relabel g2 PortPilot.g29 ([1, 0, 3, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g4 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

def g5 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg4 : Universal (edge g4) 8 :=
  LeafCertificates.relabel g4 NearLeaf.g16 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

theorem boundg5 : Universal (edge g5) 10 :=
  LeafCertificates.relabel g5 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg3 : Universal (edge g3) 15 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 16 15 0)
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

def g6 : Edges 19 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g7 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (6,9), (10,6), (10,11), (10,12)]

def g8 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (5,6), (5,7)]

theorem boundg8 : Universal (edge g8) 12 :=
  LeafCertificates.relabel g8 PendantCases.g56 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PendantCases.boundg56) (by decide)

theorem boundg7 : Universal (edge g7) 16 :=
  combine_pieces g7 g8 g4 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg8) (by exact @boundg4) (by decide) (by decide)

noncomputable def a1roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g6) :=
  PortOrder.labelled g6 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests g1 g2 g7 g1) (PortOrder.four_bounds g1 g2 g7 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg7) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g7 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg6at36 : Universal (edge g6) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g6))).get ([a1] : List (PortOrder.Rule (edge g6))).get 36 18 (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g6) 36 :=
  LeafCertificates.relabel g6 g6 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg6at36) (by decide)

def g9 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (13,12), (14,13), (15,13)]

def targetg9at30grade : Fin 16 → ℕ := ([0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g10 : Edges 1 := []

theorem boundg10 : Universal (edge g10) 1 :=
  LeafCertificates.relabel g10 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

theorem targetg9at30mid : PortOrder.Middle (edge g9) 30 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g9) targetg9at30grade 30 14 16 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,false,0), (12,11,false,0), (8,7,true,0), (10,7,true,0), (13,12,false,0), (9,8,false,0), (14,13,false,0), (15,13,false,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g9) (edge g10) targetg9at30grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g11 : Edges 15 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,9), (8,7), (11,10), (12,11), (13,12), (14,12)]

def g12 : Edges 10 := [(1,0), (1,2), (1,4), (3,2), (6,5), (7,6), (8,7), (9,7)]

theorem boundg12 : Universal (edge g12) 11 :=
  LeafCertificates.relabel g12 PortBatch.g562 ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg562) (by decide)

theorem boundg11 : Universal (edge g11) 16 :=
  combine_pieces g11 g4 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg4) (by exact @boundg12) (by decide) (by decide)

def g9p0 : Rule (edge g9) :=
  labelled_rule g9 g11 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg11) (by exact @boundg1) (by decide) (by decide)

def g13 : Edges 15 := [(2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,9), (8,7), (10,0), (11,10), (12,11), (13,12), (14,12)]

def g14 : Edges 11 := [(1,0), (2,1), (2,3), (2,5), (4,3), (6,0), (7,6), (8,7), (9,8), (10,8)]

def g15 : Edges 4 := [(1,0), (1,2), (1,3)]

def g16 : Edges 10 := [(1,0), (3,2), (5,0), (6,5), (7,6), (8,7), (9,7)]

theorem boundg16 : Universal (edge g16) 10 :=
  LeafCertificates.relabel g16 PureSites.g1623 ([0, 6, 8, 7, 9, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg1623) (by decide)

def g14p2 : Rule (edge g14) :=
  labelled_rule g14 g1 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg16) (by decide) (by decide)

def g17 : Edges 4 := [(0,1), (0,3), (2,1)]

def g18 : Edges 6 := [(1,0), (2,1), (3,2), (4,3), (5,3)]

theorem boundg17 : Universal (edge g17) 4 :=
  LeafCertificates.relabel g17 PortBatch.g8 ([1, 0, 3, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem boundg18 : Universal (edge g18) 7 :=
  LeafCertificates.relabel g18 PortBatch.g584 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

def g14p1 : Rule (edge g14) :=
  labelled_rule g14 g17 g18 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg17) (by exact @boundg18) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 14 :=
  by_window ([g14p2, g14p1] : List (Rule (edge g14))).get 14 0 7 (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 6 :=
  LeafCertificates.relabel g15 DeferredCases.g6 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg13 : Universal (edge g13) 17 :=
  combine_pieces g13 g14 g15 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 6 (by exact @boundg14) (by exact @boundg15) (by decide) (by decide)

def g9p1 : Rule (edge g9) :=
  labelled_rule g9 g1 g13 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg1) (by exact @boundg13) (by decide) (by decide)

theorem targetg9at30 : Universal (edge g9) 30 :=
  ScoreSeed.by_scores ([g9p0, g9p1] : List (Rule (edge g9))).get 30 14 16 (by decide) targetg9at30mid

theorem case2 : Universal (edge g9) 30 :=
  LeafCertificates.relabel g9 g9 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg9at30) (by decide)

def g19 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (12,13), (14,12), (15,14), (16,14)]

def targetg19at32grade : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg19at32mid : PortOrder.Middle (edge g19) 32 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g19) targetg19at32grade 32 14 17 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,false,0), (12,11,false,0), (8,7,true,0), (10,7,true,0), (13,12,true,0), (14,12,false,0), (9,8,false,0), (15,14,false,0), (16,14,false,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g19) (edge g10) targetg19at32grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g20 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,9), (8,7), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g21 : Edges 11 := [(1,0), (1,2), (1,4), (3,2), (6,5), (6,7), (8,6), (9,8), (10,8)]

def g22 : Edges 5 := [(1,0), (1,2), (1,4), (3,2)]

def g23 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

theorem boundg22 : Universal (edge g22) 8 :=
  LeafCertificates.relabel g22 g4 ([3, 2, 1, 0, 4]).get false (by decide) (by decide) (by exact @boundg4) (by decide)

theorem boundg23 : Universal (edge g23) 8 :=
  LeafCertificates.relabel g23 PortBatch.g847 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg21 : Universal (edge g21) 13 :=
  combine_pieces g21 g22 g23 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg22) (by exact @boundg23) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 18 :=
  combine_pieces g20 g4 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @boundg4) (by exact @boundg21) (by decide) (by decide)

def g19p0 : Rule (edge g19) :=
  labelled_rule g19 g20 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg20) (by exact @boundg1) (by decide) (by decide)

def g24 : Edges 16 := [(2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,9), (8,7), (10,0), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g25 : Edges 12 := [(1,0), (2,1), (2,3), (2,5), (4,3), (6,0), (7,6), (7,8), (9,7), (10,9), (11,9)]

def g26 : Edges 11 := [(1,0), (3,2), (5,0), (6,5), (6,7), (8,6), (9,8), (10,8)]

def g27 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (5,3), (6,5), (7,5)]

def g28 : Edges 3 := [(1,0)]

def g29 : Edges 2 := []

def g30 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg29 : Universal (edge g29) 2 :=
  LeafCertificates.relabel g29 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg30 : Universal (edge g30) 5 :=
  LeafCertificates.relabel g30 PilotChildren.g854 ([3, 4, 0, 1, 2]).get false (by decide) (by decide) (by exact @PilotChildren.boundg854) (by decide)

def g27p5 : Rule (edge g27) :=
  labelled_rule g27 g29 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg29) (by exact @boundg30) (by decide) (by decide)

def g31 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,4), (6,4)]

def g32 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg32 : Universal (edge g32) 4 :=
  LeafCertificates.relabel g32 g2 ([2, 1, 0, 3]).get true (by decide) (by decide) (by exact @boundg2) (by decide)

def g31p4 : Rule (edge g31) :=
  labelled_rule g31 g29 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg29) (by exact @boundg32) (by decide) (by decide)

def g33 : Edges 6 := [(1,0), (2,1), (2,3), (4,2), (5,4)]

theorem boundg33 : Universal (edge g33) 6 :=
  LeafCertificates.relabel g33 PilotChildren.g727 ([4, 0, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PilotChildren.boundg727) (by decide)

def g31p5 : Rule (edge g31) :=
  labelled_rule g31 g1 g33 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg33) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 8 :=
  by_window ([g31p4, g31p5] : List (Rule (edge g31))).get 8 0 4 (by decide) (by decide)

def g27p1 : Rule (edge g27) :=
  labelled_rule g27 g1 g31 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg31) (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 10 :=
  by_window ([g27p5, g27p1] : List (Rule (edge g27))).get 10 0 5 (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 3 :=
  LeafCertificates.relabel g28 DeferredCases.g82 ([0, 2, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg82) (by decide)

theorem boundg26 : Universal (edge g26) 11 :=
  combine_pieces g26 g27 g28 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg27) (by exact @boundg28) (by decide) (by decide)

def g25p2 : Rule (edge g25) :=
  labelled_rule g25 g1 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg1) (by exact @boundg26) (by decide) (by decide)

def g25p1 : Rule (edge g25) :=
  labelled_rule g25 g17 g31 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @boundg17) (by exact @boundg31) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 16 :=
  by_window ([g25p2, g25p1] : List (Rule (edge g25))).get 16 0 8 (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 18 :=
  combine_pieces g24 g25 g15 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @boundg25) (by exact @boundg15) (by decide) (by decide)

def g19p1 : Rule (edge g19) :=
  labelled_rule g19 g1 g24 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg24) (by decide) (by decide)

theorem targetg19at32 : Universal (edge g19) 32 :=
  ScoreSeed.by_scores ([g19p0, g19p1] : List (Rule (edge g19))).get 32 14 17 (by decide) targetg19at32mid

theorem case3 : Universal (edge g19) 32 :=
  LeafCertificates.relabel g19 g19 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg19at32) (by decide)

def g34 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg34at34grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0]).get

theorem targetg34at34mid : PortOrder.Middle (edge g34) 34 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g34) targetg34at34grade 34 14 18 {12}
    [(11,12,true,0), (13,12,true,0), (15,12,false,0), (0,11,true,0), (16,15,false,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (10,7,true,0), (4,3,true,0), (5,3,true,0), (9,8,false,0), (17,15,false,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g34) (edge g10) targetg34at34grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g35 : Edges 17 := [(2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,9), (8,7), (10,0), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g36 : Edges 13 := [(1,0), (2,1), (2,3), (2,5), (4,3), (6,0), (7,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g37 : Edges 12 := [(1,0), (3,2), (5,0), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g38 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g39 : Edges 3 := [(1,0), (2,0)]

def g40 : Edges 5 := [(1,0), (2,0)]

theorem boundg39 : Universal (edge g39) 4 :=
  LeafCertificates.relabel g39 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg40 : Universal (edge g40) 5 :=
  LeafCertificates.relabel g40 PilotChildren.g356 ([0, 3, 4, 1, 2]).get true (by decide) (by decide) (by exact @PilotChildren.boundg356) (by decide)

def g38p3 : Rule (edge g38) :=
  labelled_rule g38 g39 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg39) (by exact @boundg40) (by decide) (by decide)

def g41 : Edges 6 := [(1,0), (2,0), (3,2), (3,4), (3,5)]

theorem boundg41 : Universal (edge g41) 8 :=
  LeafCertificates.relabel g41 PilotChildren.g862 ([4, 5, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

def g38p6 : Rule (edge g38) :=
  labelled_rule g38 g29 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg29) (by exact @boundg41) (by decide) (by decide)

def g42 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,3), (7,6)]

def g43 : Edges 2 := [(1,0)]

theorem boundg43 : Universal (edge g43) 2 :=
  LeafCertificates.relabel g43 DeferredCases.g3 ([1, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

def g42p3 : Rule (edge g42) :=
  labelled_rule g42 g43 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg43) (by exact @boundg40) (by decide) (by decide)

def g44 : Edges 7 := [(1,0), (2,1), (2,3), (2,4), (5,2), (6,5)]

theorem boundg44 : Universal (edge g44) 9 :=
  LeafCertificates.relabel g44 PilotChildren.g724 ([5, 0, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PilotChildren.boundg724) (by decide)

def g42p1 : Rule (edge g42) :=
  labelled_rule g42 g1 g44 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg1) (by exact @boundg44) (by decide) (by decide)

def g42p6 : Rule (edge g42) :=
  labelled_rule g42 g10 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0]).get
    1 8 (by exact @boundg10) (by exact @boundg41) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 10 :=
  by_window ([g42p3, g42p1, g42p6] : List (Rule (edge g42))).get 10 0 5 (by decide) (by decide)

def g38p7 : Rule (edge g38) :=
  labelled_rule g38 g1 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg42) (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 12 :=
  by_window ([g38p3, g38p6, g38p7] : List (Rule (edge g38))).get 12 0 5 (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 12 :=
  combine_pieces g37 g38 g28 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg38) (by exact @boundg28) (by decide) (by decide)

def g36p2 : Rule (edge g36) :=
  labelled_rule g36 g1 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg1) (by exact @boundg37) (by decide) (by decide)

def g45 : Edges 9 := [(1,0), (2,1), (2,3), (2,5), (4,3), (6,0)]

theorem boundg45 : Universal (edge g45) 9 :=
  LeafCertificates.relabel g45 SingleBranchCases.caea2234528555f82 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.c82c40d3e1b197335) (by decide)

def g36p7 : Rule (edge g36) :=
  labelled_rule g36 g39 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg39) (by exact @boundg45) (by decide) (by decide)

def g46 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

def g47 : Edges 6 := [(1,0), (2,1), (2,3), (2,5), (4,3)]

theorem boundg46 : Universal (edge g46) 8 :=
  LeafCertificates.relabel g46 g23 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg23) (by decide)

theorem boundg47 : Universal (edge g47) 8 :=
  LeafCertificates.relabel g47 PortBatch.g586 ([4, 3, 2, 1, 0, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg586) (by decide)

def g36p6 : Rule (edge g36) :=
  labelled_rule g36 g46 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 8 (by exact @boundg46) (by exact @boundg47) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 17 :=
  by_window ([g36p2, g36p7, g36p6] : List (Rule (edge g36))).get 17 0 8 (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 19 :=
  combine_pieces g35 g36 g15 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 6 (by exact @boundg36) (by exact @boundg15) (by decide) (by decide)

def g34p1 : Rule (edge g34) :=
  labelled_rule g34 g1 g35 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg1) (by exact @boundg35) (by decide) (by decide)

def g48 : Edges 17 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,9), (8,7), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g49 : Edges 12 := [(1,0), (1,2), (1,4), (3,2), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g50 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg50 : Universal (edge g50) 10 :=
  LeafCertificates.relabel g50 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg49 : Universal (edge g49) 15 :=
  combine_pieces g49 g22 g50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg22) (by exact @boundg50) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 20 :=
  combine_pieces g48 g4 g49 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 15 (by exact @boundg4) (by exact @boundg49) (by decide) (by decide)

def g34p0 : Rule (edge g34) :=
  labelled_rule g34 g48 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @boundg48) (by exact @boundg1) (by decide) (by decide)

theorem targetg34at34 : Universal (edge g34) 34 :=
  ScoreSeed.by_scores ([g34p1, g34p0] : List (Rule (edge g34))).get 34 14 18 (by decide) targetg34at34mid

theorem case4 : Universal (edge g34) 34 :=
  LeafCertificates.relabel g34 g34 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg34at34) (by decide)

def g51 : Edges 19 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g52 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

def g53 : Edges 11 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (7,10), (9,8)]

theorem boundg52 : Universal (edge g52) 10 :=
  LeafCertificates.relabel g52 g50 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg50) (by decide)

theorem boundg53 : Universal (edge g53) 19 :=
  LeafCertificates.relabel g53 PureSites.g1757 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg1757) (by decide)

def g51p11 : Rule (edge g51) :=
  labelled_rule g51 g52 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 19 (by exact @boundg52) (by exact @boundg53) (by decide) (by decide)

def g54 : Edges 13 := [(1,0), (1,2), (1,4), (3,2), (6,5), (6,7), (6,8), (6,9), (10,6), (11,10), (12,10)]

def g55 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (6,5), (7,5)]

theorem boundg55 : Universal (edge g55) 12 :=
  LeafCertificates.relabel g55 PortBatch.g837 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg837) (by decide)

theorem boundg54 : Universal (edge g54) 16 :=
  combine_pieces g54 g55 g22 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg55) (by exact @boundg22) (by decide) (by decide)

noncomputable def a2roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g51) :=
  PortOrder.labelled g51 (PortOrder.four 0 4 13 0) (PortOrder.four 0 6 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests g1 g15 g54 g1) (PortOrder.four_bounds g1 g15 g54 g1 (by exact @boundg1) (by exact @boundg15) (by exact @boundg54) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g51.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g15 g54 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g56 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (6,9), (10,6), (11,10), (12,10)]

theorem boundg56 : Universal (edge g56) 16 :=
  LeafCertificates.relabel g56 g54 ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg54) (by decide)

noncomputable def a3roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g51) :=
  PortOrder.labelled g51 (PortOrder.four 4 0 13 0) (PortOrder.four 4 0 16 0) (PortOrder.four 17 0 16 0)
    (PortOrder.forests g17 g1 g56 g1) (PortOrder.four_bounds g17 g1 g56 g1 (by exact @boundg17) (by exact @boundg1) (by exact @boundg56) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g51.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g17 g1 g56 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg51at36 : Universal (edge g51) 36 :=
  PortOrder.by_crossing ([g51p11] : List (Rule (edge g51))).get ([a2, a3] : List (PortOrder.Rule (edge g51))).get 36 18 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g51) 36 :=
  LeafCertificates.relabel g51 g51 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg51at36) (by decide)

def g57 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (13,12), (13,14), (13,15)]

def targetg57at30grade : Fin 16 → ℕ := ([0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg57at30mid : PortOrder.Middle (edge g57) 30 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g57) targetg57at30grade 30 14 16 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,false,0), (12,11,false,0), (8,7,true,0), (10,7,true,0), (13,12,false,0), (9,8,false,0), (14,13,true,0), (15,13,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g57) (edge g10) targetg57at30grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g58 : Edges 15 := [(1,0), (2,3), (2,4), (5,0), (6,5), (6,7), (6,9), (8,7), (10,0), (11,10), (12,11), (12,13), (12,14)]

def g59 : Edges 12 := [(1,0), (2,0), (3,2), (3,4), (3,6), (5,4), (7,0), (8,7), (9,8), (9,10), (9,11)]

def g60 : Edges 3 := [(0,1), (0,2)]

def g61 : Edges 11 := [(1,0), (2,0), (4,3), (6,0), (7,6), (8,7), (8,9), (8,10)]

def g62 : Edges 8 := [(1,0), (2,0), (3,0), (4,3), (5,4), (5,6), (5,7)]

def g63 : Edges 7 := [(1,0), (2,0), (3,0), (4,3)]

theorem boundg63 : Universal (edge g63) 7 :=
  LeafCertificates.relabel g63 PortBatch.g502 ([0, 3, 6, 1, 2, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg502) (by decide)

def g62p5 : Rule (edge g62) :=
  labelled_rule g62 g1 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg63) (by decide) (by decide)

def g64 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg60 : Universal (edge g60) 4 :=
  LeafCertificates.relabel g60 g39 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg39) (by decide)

theorem boundg64 : Universal (edge g64) 6 :=
  LeafCertificates.relabel g64 g15 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg15) (by decide)

def g62p4 : Rule (edge g62) :=
  labelled_rule g62 g60 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg60) (by exact @boundg64) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 12 :=
  by_window ([g62p5, g62p4] : List (Rule (edge g62))).get 12 0 6 (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 12 :=
  combine_pieces g61 g62 g28 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 3 (by exact @boundg62) (by exact @boundg28) (by decide) (by decide)

def g59p3 : Rule (edge g59) :=
  labelled_rule g59 g1 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg1) (by exact @boundg61) (by decide) (by decide)

def g65 : Edges 7 := [(1,0), (2,0), (3,2), (4,3), (4,5), (4,6)]

theorem boundg65 : Universal (edge g65) 10 :=
  LeafCertificates.relabel g65 PureSites.g1337 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1337) (by decide)

def g59p2 : Rule (edge g59) :=
  labelled_rule g59 g17 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 10 (by exact @boundg17) (by exact @boundg65) (by decide) (by decide)

def g66 : Edges 7 := [(1,0), (2,0), (3,2), (3,4), (3,6), (5,4)]

theorem boundg66 : Universal (edge g66) 8 :=
  LeafCertificates.relabel g66 PureSites.g1739 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1739) (by decide)

def g59p7 : Rule (edge g59) :=
  labelled_rule g59 g15 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @boundg15) (by exact @boundg66) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 16 :=
  by_window ([g59p3, g59p2, g59p7] : List (Rule (edge g59))).get 16 0 8 (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 16 :=
  combine_pieces g58 g59 g60 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @boundg59) (by exact @boundg60) (by decide) (by decide)

def g57p2 : Rule (edge g57) :=
  labelled_rule g57 g58 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg58) (by exact @boundg1) (by decide) (by decide)

def g67 : Edges 15 := [(2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,9), (8,7), (10,0), (11,10), (12,11), (12,13), (12,14)]

def g68 : Edges 11 := [(1,0), (2,1), (2,3), (2,5), (4,3), (6,0), (7,6), (8,7), (8,9), (8,10)]

def g69 : Edges 10 := [(1,0), (3,2), (5,0), (6,5), (7,6), (7,8), (7,9)]

theorem boundg69 : Universal (edge g69) 10 :=
  combine_pieces g69 g65 g28 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @boundg65) (by exact @boundg28) (by decide) (by decide)

def g68p2 : Rule (edge g68) :=
  labelled_rule g68 g1 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg69) (by decide) (by decide)

def g70 : Edges 6 := [(1,0), (2,1), (3,2), (3,4), (3,5)]

theorem boundg70 : Universal (edge g70) 8 :=
  LeafCertificates.relabel g70 PilotChildren.g906 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg906) (by decide)

def g68p1 : Rule (edge g68) :=
  labelled_rule g68 g17 g70 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @boundg17) (by exact @boundg70) (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 16 :=
  by_window ([g68p2, g68p1] : List (Rule (edge g68))).get 16 0 8 (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 17 :=
  combine_pieces g67 g68 g15 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @boundg68) (by exact @boundg15) (by decide) (by decide)

def g57p1 : Rule (edge g57) :=
  labelled_rule g57 g1 g67 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg1) (by exact @boundg67) (by decide) (by decide)

theorem targetg57at30 : Universal (edge g57) 30 :=
  ScoreSeed.by_scores ([g57p2, g57p1] : List (Rule (edge g57))).get 30 14 16 (by decide) targetg57at30mid

theorem case6 : Universal (edge g57) 30 :=
  LeafCertificates.relabel g57 g57 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg57at30) (by decide)

def g71 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (12,13), (14,12), (14,15), (14,16)]

def targetg71at32grade : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg71at32mid : PortOrder.Middle (edge g71) 32 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g71) targetg71at32grade 32 14 17 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,false,0), (12,11,false,0), (8,7,true,0), (10,7,true,0), (14,12,false,0), (9,8,false,0), (15,14,true,0), (16,14,true,0), (13,12,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g71) (edge g10) targetg71at32grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g72 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,9), (8,7), (11,10), (11,12), (13,11), (13,14), (13,15)]

def g73 : Edges 11 := [(1,0), (1,2), (1,4), (3,2), (6,5), (6,7), (8,6), (8,9), (8,10)]

def g74 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg74 : Universal (edge g74) 8 :=
  LeafCertificates.relabel g74 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg73 : Universal (edge g73) 13 :=
  combine_pieces g73 g22 g74 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg22) (by exact @boundg74) (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 18 :=
  combine_pieces g72 g4 g73 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @boundg4) (by exact @boundg73) (by decide) (by decide)

def g71p0 : Rule (edge g71) :=
  labelled_rule g71 g72 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg72) (by exact @boundg1) (by decide) (by decide)

def g75 : Edges 16 := [(2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,9), (8,7), (10,0), (11,10), (11,12), (13,11), (13,14), (13,15)]

def g76 : Edges 12 := [(1,0), (2,1), (2,3), (2,5), (4,3), (6,0), (7,6), (7,8), (9,7), (9,10), (9,11)]

def g77 : Edges 11 := [(1,0), (3,2), (5,0), (6,5), (6,7), (8,6), (8,9), (8,10)]

def g78 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (5,3), (5,6), (5,7)]

def g79 : Edges 7 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg79 : Universal (edge g79) 7 :=
  LeafCertificates.relabel g79 SingleBranchCases.c2f47caf7cc521968 ([0, 1, 4, 5, 6, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.c7510264fea5dbd70) (by decide)

def g78p5 : Rule (edge g78) :=
  labelled_rule g78 g1 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg79) (by decide) (by decide)

def g80 : Edges 4 := [(1,0), (2,0)]

theorem boundg80 : Universal (edge g80) 4 :=
  LeafCertificates.relabel g80 DeferredCases.g56 ([1, 2, 3, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg56) (by decide)

def g78p3 : Rule (edge g78) :=
  labelled_rule g78 g60 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg60) (by exact @boundg80) (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 11 :=
  by_window ([g78p5, g78p3] : List (Rule (edge g78))).get 11 0 4 (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 11 :=
  combine_pieces g77 g78 g28 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg78) (by exact @boundg28) (by decide) (by decide)

def g76p2 : Rule (edge g76) :=
  labelled_rule g76 g1 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg1) (by exact @boundg77) (by decide) (by decide)

def g81 : Edges 8 := [(1,0), (2,1), (2,3), (2,5), (4,3), (6,0)]

theorem boundg81 : Universal (edge g81) 8 :=
  LeafCertificates.relabel g81 SingleBranchCases.cbd55ef5634f78c8d ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @SingleBranchCases.c23b8c1b1f88d9080) (by decide)

def g76p7 : Rule (edge g76) :=
  labelled_rule g76 g60 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg60) (by exact @boundg81) (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 16 :=
  by_window ([g76p2, g76p7] : List (Rule (edge g76))).get 16 0 8 (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 18 :=
  combine_pieces g75 g76 g15 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @boundg76) (by exact @boundg15) (by decide) (by decide)

def g71p1 : Rule (edge g71) :=
  labelled_rule g71 g1 g75 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg75) (by decide) (by decide)

theorem targetg71at32 : Universal (edge g71) 32 :=
  ScoreSeed.by_scores ([g71p0, g71p1] : List (Rule (edge g71))).get 32 14 17 (by decide) targetg71at32mid

theorem case7 : Universal (edge g71) 32 :=
  LeafCertificates.relabel g71 g71 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg71at32) (by decide)

def g82 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def targetg82at34grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0]).get

theorem targetg82at34mid : PortOrder.Middle (edge g82) 34 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g82) targetg82at34grade 34 14 18 {12}
    [(11,12,true,0), (15,12,false,0), (0,11,true,0), (16,15,true,0), (17,15,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (10,7,true,0), (4,3,true,0), (5,3,true,0), (9,8,false,0), (13,12,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g82) (edge g10) targetg82at34grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g83 : Edges 17 := [(2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,9), (8,7), (10,0), (11,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g84 : Edges 13 := [(1,0), (2,1), (2,3), (2,5), (4,3), (6,0), (7,6), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g85 : Edges 12 := [(1,0), (3,2), (5,0), (6,5), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g86 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g87 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (3,5)]

theorem boundg87 : Universal (edge g87) 8 :=
  LeafCertificates.relabel g87 SingleBranchCases.c851ea67f6066d784 ([0, 1, 4, 5, 6, 7, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.c8516f48ec7bd556e) (by decide)

def g86p6 : Rule (edge g86) :=
  labelled_rule g86 g1 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg87) (by decide) (by decide)

def g86p3 : Rule (edge g86) :=
  labelled_rule g86 g60 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg60) (by exact @boundg40) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 12 :=
  by_window ([g86p6, g86p3] : List (Rule (edge g86))).get 12 0 5 (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 12 :=
  combine_pieces g85 g86 g28 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg86) (by exact @boundg28) (by decide) (by decide)

def g84p2 : Rule (edge g84) :=
  labelled_rule g84 g1 g85 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg1) (by exact @boundg85) (by decide) (by decide)

def g84p7 : Rule (edge g84) :=
  labelled_rule g84 g60 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg60) (by exact @boundg45) (by decide) (by decide)

def g88 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg88 : Universal (edge g88) 8 :=
  LeafCertificates.relabel g88 g74 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg74) (by decide)

def g84p6 : Rule (edge g84) :=
  labelled_rule g84 g88 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 8 (by exact @boundg88) (by exact @boundg47) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 17 :=
  by_window ([g84p2, g84p7, g84p6] : List (Rule (edge g84))).get 17 0 8 (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 19 :=
  combine_pieces g83 g84 g15 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 6 (by exact @boundg84) (by exact @boundg15) (by decide) (by decide)

def g82p1 : Rule (edge g82) :=
  labelled_rule g82 g1 g83 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg1) (by exact @boundg83) (by decide) (by decide)

def g89 : Edges 17 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,9), (8,7), (11,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g90 : Edges 12 := [(1,0), (1,2), (1,4), (3,2), (6,5), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg90 : Universal (edge g90) 15 :=
  LeafCertificates.relabel g90 g3 ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg3) (by decide)

theorem boundg89 : Universal (edge g89) 20 :=
  combine_pieces g89 g4 g90 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 15 (by exact @boundg4) (by exact @boundg90) (by decide) (by decide)

def g82p0 : Rule (edge g82) :=
  labelled_rule g82 g89 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @boundg89) (by exact @boundg1) (by decide) (by decide)

theorem targetg82at34 : Universal (edge g82) 34 :=
  ScoreSeed.by_scores ([g82p1, g82p0] : List (Rule (edge g82))).get 34 14 18 (by decide) targetg82at34mid

theorem case8 : Universal (edge g82) 34 :=
  LeafCertificates.relabel g82 g82 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg82at34) (by decide)

def g91 : Edges 19 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g92 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

theorem boundg92 : Universal (edge g92) 10 :=
  LeafCertificates.relabel g92 g5 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg5) (by decide)

def g91p11 : Rule (edge g91) :=
  labelled_rule g91 g92 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 19 (by exact @boundg92) (by exact @boundg53) (by decide) (by decide)

def g93 : Edges 13 := [(1,0), (1,2), (1,4), (3,2), (6,5), (6,7), (6,8), (6,9), (10,6), (10,11), (10,12)]

theorem boundg93 : Universal (edge g93) 16 :=
  LeafCertificates.relabel g93 g7 ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg7) (by decide)

noncomputable def a4roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g91) :=
  PortOrder.labelled g91 (PortOrder.four 0 4 13 0) (PortOrder.four 0 6 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests g1 g15 g93 g1) (PortOrder.four_bounds g1 g15 g93 g1 (by exact @boundg1) (by exact @boundg15) (by exact @boundg93) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g91.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g15 g93 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a5roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g91) :=
  PortOrder.labelled g91 (PortOrder.four 4 0 13 0) (PortOrder.four 4 0 16 0) (PortOrder.four 17 0 16 0)
    (PortOrder.forests g17 g1 g7 g1) (PortOrder.four_bounds g17 g1 g7 g1 (by exact @boundg17) (by exact @boundg1) (by exact @boundg7) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g91.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g17 g1 g7 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg91at36 : Universal (edge g91) 36 :=
  PortOrder.by_crossing ([g91p11] : List (Rule (edge g91))).get ([a4, a5] : List (PortOrder.Rule (edge g91))).get 36 18 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g91) 36 :=
  LeafCertificates.relabel g91 g91 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg91at36) (by decide)

def g94 : Edges 16 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (9,11), (12,9), (13,12), (14,13), (15,13)]

def g95 : Edges 5 := []

def g96 : Edges 10 := [(0,1), (3,0), (3,4), (3,5), (6,3), (7,6), (8,7), (9,7)]

theorem boundg95 : Universal (edge g95) 5 :=
  LeafCertificates.relabel g95 LeafTrials.g4 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @LeafTrials.boundg4) (by decide)

def g97 : Edges 9 := [(0,1), (2,0), (2,3), (2,4), (5,2), (6,5), (7,6), (8,6)]

def g98 : Edges 4 := [(1,0), (2,1), (3,1)]

def g99 : Edges 4 := [(0,1)]

theorem boundg98 : Universal (edge g98) 5 :=
  LeafCertificates.relabel g98 NearLeaf.g142 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem boundg99 : Universal (edge g99) 4 :=
  LeafCertificates.relabel g99 DeferredCases.g81 ([3, 1, 0, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg81) (by decide)

def g97p2 : Rule (edge g97) :=
  labelled_rule g97 g98 g99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 4 (by exact @boundg98) (by exact @boundg99) (by decide) (by decide)

def g100 : Edges 6 := [(0,1), (2,0), (2,3), (2,4), (5,2)]

theorem boundg100 : Universal (edge g100) 8 :=
  LeafCertificates.relabel g100 PortPilot.g62 ([0, 5, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg62) (by decide)

def g97p6 : Rule (edge g97) :=
  labelled_rule g97 g29 g100 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg29) (by exact @boundg100) (by decide) (by decide)

def g101 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg101 : Universal (edge g101) 7 :=
  LeafCertificates.relabel g101 PortPilot.g64 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def g97p5 : Rule (edge g97) :=
  labelled_rule g97 g39 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg39) (by exact @boundg101) (by decide) (by decide)

theorem boundg97 : Universal (edge g97) 12 :=
  by_window ([g97p2, g97p6, g97p5] : List (Rule (edge g97))).get 12 2 4 (by decide) (by decide)

theorem boundg96 : Universal (edge g96) 12 :=
  combine_pieces g96 g97 g10 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 1 (by exact @boundg97) (by exact @boundg10) (by decide) (by decide)

def g94p2 : Rule (edge g94) :=
  labelled_rule g94 g95 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    5 12 (by exact @boundg95) (by exact @boundg96) (by decide) (by decide)

def g102 : Edges 15 := [(1,2), (3,1), (4,1), (5,1), (6,1), (7,1), (8,0), (8,9), (8,10), (11,8), (12,11), (13,12), (14,12)]

def g103 : Edges 7 := [(0,1), (2,0), (3,0), (4,0), (5,0), (6,0)]

def g104 : Edges 8 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,5), (7,5)]

theorem boundg103 : Universal (edge g103) 11 :=
  LeafCertificates.relabel g103 LeafTrials.g25 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @LeafTrials.boundg25) (by decide)

theorem boundg104 : Universal (edge g104) 11 :=
  LeafCertificates.relabel g104 SingleBranchCases.c5779427ccc893a84 ([1, 0, 5, 6, 2, 3, 4, 7]).get true (by decide) (by decide) (by exact @SingleBranchCases.c37a0065287eaaa9c) (by decide)

theorem boundg102 : Universal (edge g102) 18 :=
  combine_pieces g102 g103 g104 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    11 11 (by exact @boundg103) (by exact @boundg104) (by decide) (by decide)

def g94p1 : Rule (edge g94) :=
  labelled_rule g94 g102 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    18 0 (by exact @boundg102) (by exact @boundg1) (by decide) (by decide)

theorem targetg94at30 : Universal (edge g94) 30 :=
  by_window ([g94p2, g94p1] : List (Rule (edge g94))).get 30 5 0 (by decide) (by decide)

theorem case10 : Universal (edge g94) 30 :=
  LeafCertificates.relabel g94 g94 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg94at30) (by decide)

def g105 : Edges 17 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (9,11), (12,9), (12,13), (14,12), (15,14), (16,14)]

def g106 : Edges 11 := [(0,1), (3,0), (3,4), (3,5), (6,3), (6,7), (8,6), (9,8), (10,8)]

def g107 : Edges 10 := [(0,1), (2,0), (2,3), (2,4), (5,2), (5,6), (7,5), (8,7), (9,7)]

def g108 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg108 : Universal (edge g108) 6 :=
  LeafCertificates.relabel g108 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

def g107p2 : Rule (edge g107) :=
  labelled_rule g107 g108 g99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 4 (by exact @boundg108) (by exact @boundg99) (by decide) (by decide)

def g109 : Edges 6 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg109 : Universal (edge g109) 7 :=
  LeafCertificates.relabel g109 PilotChildren.g222 ([0, 4, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PilotChildren.boundg222) (by decide)

def g107p5 : Rule (edge g107) :=
  labelled_rule g107 g39 g109 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg39) (by exact @boundg109) (by decide) (by decide)

def g110 : Edges 7 := [(0,1), (2,0), (2,3), (2,4), (5,2), (5,6)]

theorem boundg110 : Universal (edge g110) 9 :=
  LeafCertificates.relabel g110 PortBatch.g759 ([3, 4, 2, 5, 6, 1, 0]).get true (by decide) (by decide) (by exact @PortBatch.boundg759) (by decide)

def g107p7 : Rule (edge g107) :=
  labelled_rule g107 g29 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 9 (by exact @boundg29) (by exact @boundg110) (by decide) (by decide)

theorem boundg107 : Universal (edge g107) 13 :=
  by_window ([g107p2, g107p5, g107p7] : List (Rule (edge g107))).get 13 2 4 (by decide) (by decide)

theorem boundg106 : Universal (edge g106) 13 :=
  combine_pieces g106 g107 g10 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 1 (by exact @boundg107) (by exact @boundg10) (by decide) (by decide)

def g105p2 : Rule (edge g105) :=
  labelled_rule g105 g95 g106 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    5 13 (by exact @boundg95) (by exact @boundg106) (by decide) (by decide)

def g111 : Edges 16 := [(1,2), (3,1), (4,1), (5,1), (6,1), (7,1), (8,0), (8,9), (8,10), (11,8), (11,12), (13,11), (14,13), (15,13)]

def g112 : Edges 9 := [(1,0), (1,2), (1,3), (4,1), (4,5), (6,4), (7,6), (8,6)]

theorem boundg112 : Universal (edge g112) 12 :=
  LeafCertificates.relabel g112 SingleBranchCases.ced01f9c9b5c59624 ([3, 2, 4, 5, 0, 1, 6, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.c9b8a4269e72ceaf0) (by decide)

theorem boundg111 : Universal (edge g111) 19 :=
  combine_pieces g111 g103 g112 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    11 12 (by exact @boundg103) (by exact @boundg112) (by decide) (by decide)

def g105p1 : Rule (edge g105) :=
  labelled_rule g105 g111 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg111) (by exact @boundg1) (by decide) (by decide)

theorem targetg105at32 : Universal (edge g105) 32 :=
  by_window ([g105p2, g105p1] : List (Rule (edge g105))).get 32 5 0 (by decide) (by decide)

theorem case11 : Universal (edge g105) 32 :=
  LeafCertificates.relabel g105 g105 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg105at32) (by decide)

def g113 : Edges 16 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (9,11), (12,9), (13,12), (13,14), (13,15)]

def g114 : Edges 10 := [(0,1), (3,0), (3,4), (3,5), (6,3), (7,6), (7,8), (7,9)]

def g115 : Edges 9 := [(0,1), (2,0), (2,3), (2,4), (5,2), (6,5), (6,7), (6,8)]

def g116 : Edges 8 := [(0,1), (2,0), (2,3), (2,4), (5,2)]

theorem boundg116 : Universal (edge g116) 8 :=
  LeafCertificates.relabel g116 PortBatch.g496 ([1, 2, 0, 3, 7, 6, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg496) (by decide)

def g115p6 : Rule (edge g115) :=
  labelled_rule g115 g1 g116 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg116) (by decide) (by decide)

def g115p2 : Rule (edge g115) :=
  labelled_rule g115 g15 g99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg15) (by exact @boundg99) (by decide) (by decide)

def g115p5 : Rule (edge g115) :=
  labelled_rule g115 g60 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg60) (by exact @boundg101) (by decide) (by decide)

theorem boundg115 : Universal (edge g115) 13 :=
  by_window ([g115p6, g115p2, g115p5] : List (Rule (edge g115))).get 13 0 4 (by decide) (by decide)

theorem boundg114 : Universal (edge g114) 13 :=
  combine_pieces g114 g115 g10 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 1 (by exact @boundg115) (by exact @boundg10) (by decide) (by decide)

def g113p2 : Rule (edge g113) :=
  labelled_rule g113 g95 g114 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    5 13 (by exact @boundg95) (by exact @boundg114) (by decide) (by decide)

def g117 : Edges 15 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (9,11), (12,9)]

def g118 : Edges 13 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (9,11), (12,9)]

def g119 : Edges 7 := [(0,1), (3,0), (3,4), (3,5), (6,3)]

theorem boundg119 : Universal (edge g119) 8 :=
  LeafCertificates.relabel g119 PilotChildren.g194 ([0, 5, 6, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PilotChildren.boundg194) (by decide)

def g118p2 : Rule (edge g118) :=
  labelled_rule g118 g95 g119 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 8 (by exact @boundg95) (by exact @boundg119) (by decide) (by decide)

def g120 : Edges 11 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2)]

theorem boundg120 : Universal (edge g120) 14 :=
  LeafCertificates.relabel g120 PendantCases.g772 ([10, 0, 1, 7, 2, 3, 4, 5, 6, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg772) (by decide)

def g118p9 : Rule (edge g118) :=
  labelled_rule g118 g10 g120 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 14 (by exact @boundg10) (by exact @boundg120) (by decide) (by decide)

theorem boundg118 : Universal (edge g118) 19 :=
  by_window ([g118p2, g118p9] : List (Rule (edge g118))).get 19 1 8 (by decide) (by decide)

theorem boundg117 : Universal (edge g117) 19 :=
  combine_pieces g117 g118 g29 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    19 2 (by exact @boundg118) (by exact @boundg29) (by decide) (by decide)

def g113p13 : Rule (edge g113) :=
  labelled_rule g113 g1 g117 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @boundg1) (by exact @boundg117) (by decide) (by decide)

theorem targetg113at30 : Universal (edge g113) 30 :=
  by_window ([g113p2, g113p13] : List (Rule (edge g113))).get 30 0 13 (by decide) (by decide)

theorem case12 : Universal (edge g113) 30 :=
  LeafCertificates.relabel g113 g113 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg113at30) (by decide)

def g121 : Edges 17 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (9,11), (12,9), (12,13), (14,12), (14,15), (14,16)]

def g122 : Edges 16 := [(1,2), (3,1), (4,1), (5,1), (6,1), (7,1), (8,0), (8,9), (8,10), (11,8), (11,12), (13,11), (13,14), (13,15)]

def g123 : Edges 9 := [(1,0), (1,2), (1,3), (4,1), (4,5), (6,4), (6,7), (6,8)]

theorem boundg123 : Universal (edge g123) 12 :=
  LeafCertificates.relabel g123 SingleBranchCases.cf928ea669e1068fe ([4, 3, 5, 6, 1, 2, 0, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.cc24390ce309d60d4) (by decide)

theorem boundg122 : Universal (edge g122) 19 :=
  combine_pieces g122 g103 g123 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    11 12 (by exact @boundg103) (by exact @boundg123) (by decide) (by decide)

def g121p1 : Rule (edge g121) :=
  labelled_rule g121 g122 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg122) (by exact @boundg1) (by decide) (by decide)

def g124 : Edges 8 := [(0,1), (0,2), (3,0), (3,4), (5,3), (5,6), (5,7)]

def g125 : Edges 8 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g126 : Edges 7 := [(0,1), (0,2), (3,0), (3,4)]

theorem boundg126 : Universal (edge g126) 7 :=
  LeafCertificates.relabel g126 PureSites.g2328 ([4, 5, 6, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PureSites.boundg2328) (by decide)

def g124p5 : Rule (edge g124) :=
  labelled_rule g124 g1 g126 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg126) (by decide) (by decide)

def g127 : Edges 4 := [(0,1), (0,2)]

theorem boundg127 : Universal (edge g127) 4 :=
  LeafCertificates.relabel g127 g80 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg80) (by decide)

def g124p3 : Rule (edge g124) :=
  labelled_rule g124 g60 g127 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg60) (by exact @boundg127) (by decide) (by decide)

theorem boundg124 : Universal (edge g124) 11 :=
  by_window ([g124p5, g124p3] : List (Rule (edge g124))).get 11 0 4 (by decide) (by decide)

theorem boundg125 : Universal (edge g125) 13 :=
  LeafCertificates.relabel g125 PendantCases.g761 ([0, 1, 7, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg761) (by decide)

def g121p0 : Rule (edge g121) :=
  labelled_rule g121 g124 g125 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 13 (by exact @boundg124) (by exact @boundg125) (by decide) (by decide)

theorem targetg121at32 : Universal (edge g121) 32 :=
  by_window ([g121p1, g121p0] : List (Rule (edge g121))).get 32 11 0 (by decide) (by decide)

theorem case13 : Universal (edge g121) 32 :=
  LeafCertificates.relabel g121 g121 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg121at32) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow17
