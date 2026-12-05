import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer03x03
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer06x02
import Sumner_PortCases01
import Sumner_PortCases04
import Sumner_PortCases15
import Sumner_PortPilotPieces
import Sumner_PureSitesLayer03x01
import Sumner_PureSitesLayer04x03
import Sumner_PureSitesLayer07x02
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow29
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(0,1), (0,8), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g1 : Edges 0 := []

def g2 : Edges 4 := [(1,0), (1,2), (3,2)]

def g3 : Edges 12 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg2 : Universal (edge g2) 4 :=
  LeafCertificates.relabel g2 PortBatch.g8 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g4 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

def g5 : Edges 5 := [(0,1), (1,2), (3,2), (4,2)]

theorem boundg4 : Universal (edge g4) 10 :=
  LeafCertificates.relabel g4 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg5 : Universal (edge g5) 7 :=
  LeafCertificates.relabel g5 PortPilot.g64 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg3 : Universal (edge g3) 14 :=
  combine_pieces g3 g4 g5 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 7 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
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

def g6 : Edges 19 := [(0,1), (0,8), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g7 : Edges 13 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9), (10,6), (10,11), (10,12)]

def g8 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (5,6), (5,7)]

theorem boundg8 : Universal (edge g8) 12 :=
  LeafCertificates.relabel g8 PendantCases.g56 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PendantCases.boundg56) (by decide)

theorem boundg7 : Universal (edge g7) 15 :=
  combine_pieces g7 g8 g5 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 7 (by exact @boundg8) (by exact @boundg5) (by decide) (by decide)

noncomputable def a1roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g6) :=
  PortOrder.labelled g6 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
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

def g9 : Edges 16 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (8,10), (12,11), (13,12), (14,13), (15,13)]

def targetg9at30grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0]).get

def g10 : Edges 1 := []

theorem boundg10 : Universal (edge g10) 1 :=
  LeafCertificates.relabel g10 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

theorem targetg9at30mid : PortOrder.Middle (edge g9) 30 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g9) targetg9at30grade 30 13 16 {8}
    [(7,8,true,0), (9,8,true,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (11,0,true,0), (3,2,true,0), (12,11,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (13,12,false,0), (14,13,false,0), (15,13,false,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g9) (edge g10) targetg9at30grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g11 : Edges 15 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (11,10), (12,11), (13,12), (14,12)]

def g12 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]

def g13 : Edges 10 := [(0,5), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7)]

theorem boundg12 : Universal (edge g12) 8 :=
  LeafCertificates.relabel g12 DeferredCases.g20 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @DeferredCases.boundg20) (by decide)

def g14 : Edges 6 := [(0,1), (2,1), (3,2), (4,3), (5,3)]

def g15 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg14 : Universal (edge g14) 8 :=
  LeafCertificates.relabel g14 SingleBranchCases.c799c2a9c2039b151 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @SingleBranchCases.cb2d8d0798cef3c69) (by decide)

theorem boundg15 : Universal (edge g15) 6 :=
  LeafCertificates.relabel g15 DeferredCases.g6 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg13 : Universal (edge g13) 12 :=
  combine_pieces g13 g14 g15 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg14) (by exact @boundg15) (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 17 :=
  combine_pieces g11 g12 g13 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg12) (by exact @boundg13) (by decide) (by decide)

def g9p1 : Rule (edge g9) :=
  labelled_rule g9 g11 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg11) (by exact @boundg1) (by decide) (by decide)

def g16 : Edges 15 := [(0,1), (0,10), (3,2), (4,2), (5,2), (6,1), (7,6), (7,8), (7,9), (11,10), (12,11), (13,12), (14,12)]

def g17 : Edges 11 := [(0,1), (0,6), (2,1), (3,2), (3,4), (3,5), (7,6), (8,7), (9,8), (10,8)]

def g18 : Edges 4 := [(1,0), (2,0), (3,0)]

def g19 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7)]

theorem boundg19 : Universal (edge g19) 11 :=
  LeafCertificates.relabel g19 PureSites.g625 ([4, 0, 1, 2, 3, 9, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg625) (by decide)

def g17p0 : Rule (edge g17) :=
  labelled_rule g17 g1 g19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg1) (by exact @boundg19) (by decide) (by decide)

def g20 : Edges 3 := [(0,1), (0,2)]

def g21 : Edges 7 := [(0,1), (0,2), (3,2), (4,3), (5,4), (6,4)]

theorem boundg20 : Universal (edge g20) 4 :=
  LeafCertificates.relabel g20 DeferredCases.g49 ([0, 1, 2]).get true (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg21 : Universal (edge g21) 8 :=
  LeafCertificates.relabel g21 PureSites.g1855 ([5, 6, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg1855) (by decide)

def g17p2 : Rule (edge g17) :=
  labelled_rule g17 g20 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @boundg20) (by exact @boundg21) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 16 :=
  by_window ([g17p0, g17p2] : List (Rule (edge g17))).get 16 0 8 (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 6 :=
  LeafCertificates.relabel g18 g15 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg15) (by decide)

theorem boundg16 : Universal (edge g16) 17 :=
  combine_pieces g16 g17 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @boundg17) (by exact @boundg18) (by decide) (by decide)

def g9p2 : Rule (edge g9) :=
  labelled_rule g9 g1 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg1) (by exact @boundg16) (by decide) (by decide)

theorem targetg9at30 : Universal (edge g9) 30 :=
  ScoreSeed.by_scores ([g9p1, g9p2] : List (Rule (edge g9))).get 30 13 16 (by decide) targetg9at30mid

theorem case2 : Universal (edge g9) 30 :=
  LeafCertificates.relabel g9 g9 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg9at30) (by decide)

def g22 : Edges 17 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (8,10), (12,11), (12,13), (14,12), (15,14), (16,14)]

def targetg22at32grade : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg22at32mid : PortOrder.Middle (edge g22) 32 15 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g22) targetg22at32grade 32 15 17 {3}
    [(2,3,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (9,8,true,0), (10,8,true,0), (14,12,false,0), (15,14,false,0), (16,14,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g22) (edge g10) targetg22at32grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g23 : Edges 16 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g24 : Edges 11 := [(0,5), (2,1), (2,3), (2,4), (6,5), (6,7), (8,6), (9,8), (10,8)]

def g25 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (5,4), (6,4)]

theorem boundg25 : Universal (edge g25) 8 :=
  LeafCertificates.relabel g25 SingleBranchCases.c927cb0b667b04fdf ([3, 2, 0, 1, 4, 5, 6]).get false (by decide) (by decide) (by exact @SingleBranchCases.cdff3f0aed8129e77) (by decide)

theorem boundg24 : Universal (edge g24) 12 :=
  combine_pieces g24 g15 g25 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg15) (by exact @boundg25) (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 17 :=
  combine_pieces g23 g12 g24 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg12) (by exact @boundg24) (by decide) (by decide)

def g22p1 : Rule (edge g22) :=
  labelled_rule g22 g23 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg23) (by exact @boundg1) (by decide) (by decide)

def g26 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (7,9), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g27 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (7,9)]

def g28 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

theorem boundg27 : Universal (edge g27) 18 :=
  LeafCertificates.relabel g27 SingleBranchCases.c58f0c7f8e8ba9d4c ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @SingleBranchCases.c5e299d77bd77c2b5) (by decide)

theorem boundg28 : Universal (edge g28) 8 :=
  LeafCertificates.relabel g28 PortBatch.g847 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg26 : Universal (edge g26) 18 :=
  combine_pieces g26 g27 g28 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 8 (by exact @boundg27) (by exact @boundg28) (by decide) (by decide)

def g22p0 : Rule (edge g22) :=
  labelled_rule g22 g1 g26 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg26) (by decide) (by decide)

theorem targetg22at32 : Universal (edge g22) 32 :=
  ScoreSeed.by_scores ([g22p1, g22p0] : List (Rule (edge g22))).get 32 15 17 (by decide) targetg22at32mid

theorem case3 : Universal (edge g22) 32 :=
  LeafCertificates.relabel g22 g22 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg22at32) (by decide)

def g29 : Edges 18 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg29at34grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0]).get

theorem targetg29at34mid : PortOrder.Middle (edge g29) 34 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g29) targetg29at34grade 34 15 19 {12}
    [(11,12,true,0), (15,12,false,0), (0,11,false,0), (16,15,false,0), (17,15,false,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,true,0), (10,8,true,0), (13,12,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g29) (edge g10) targetg29at34grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g30 : Edges 17 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g31 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,5), (7,5)]

def g32 : Edges 9 := [(0,1), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8)]

def g33 : Edges 3 := [(1,0), (2,0)]

def g34 : Edges 4 := [(0,1)]

theorem boundg33 : Universal (edge g33) 4 :=
  LeafCertificates.relabel g33 g20 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg20) (by decide)

theorem boundg34 : Universal (edge g34) 4 :=
  LeafCertificates.relabel g34 DeferredCases.g81 ([3, 1, 0, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg81) (by decide)

def g31p2 : Rule (edge g31) :=
  labelled_rule g31 g33 g34 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg33) (by exact @boundg34) (by decide) (by decide)

def g35 : Edges 2 := []

def g36 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg35 : Universal (edge g35) 2 :=
  LeafCertificates.relabel g35 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg36 : Universal (edge g36) 8 :=
  LeafCertificates.relabel g36 NearLeaf.g16 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

def g31p5 : Rule (edge g31) :=
  labelled_rule g31 g35 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg35) (by exact @boundg36) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 12 :=
  by_window ([g31p2, g31p5] : List (Rule (edge g31))).get 12 2 4 (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 11 :=
  LeafCertificates.relabel g32 PureSites.g2075 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg2075) (by decide)

theorem boundg30 : Universal (edge g30) 19 :=
  combine_pieces g30 g31 g32 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 11 (by exact @boundg31) (by exact @boundg32) (by decide) (by decide)

def g29p1 : Rule (edge g29) :=
  labelled_rule g29 g30 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg30) (by exact @boundg1) (by decide) (by decide)

def g37 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (7,9), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g38 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg38 : Universal (edge g38) 10 :=
  LeafCertificates.relabel g38 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg37 : Universal (edge g37) 20 :=
  combine_pieces g37 g27 g38 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    18 10 (by exact @boundg27) (by exact @boundg38) (by decide) (by decide)

def g29p0 : Rule (edge g29) :=
  labelled_rule g29 g1 g37 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg1) (by exact @boundg37) (by decide) (by decide)

theorem targetg29at34 : Universal (edge g29) 34 :=
  ScoreSeed.by_scores ([g29p1, g29p0] : List (Rule (edge g29))).get 34 15 19 (by decide) targetg29at34mid

theorem case4 : Universal (edge g29) 34 :=
  LeafCertificates.relabel g29 g29 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg29at34) (by decide)

def g39 : Edges 19 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def targetg39at36grade : Fin 19 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0]).get

theorem targetg39at36mid : PortOrder.Middle (edge g39) 36 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge g39) targetg39at36grade 36 16 21 {12}
    [(11,12,true,0), (13,12,true,0), (16,12,false,0), (0,11,false,0), (17,16,false,0), (18,16,false,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,true,0), (10,8,true,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g39) (edge g10) targetg39at36grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g40 : Edges 18 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (11,10), (11,12), (11,13), (11,14), (15,11), (16,15), (17,15)]

def g41 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,2), (7,6), (8,6)]

def g42 : Edges 5 := [(0,1)]

theorem boundg42 : Universal (edge g42) 5 :=
  LeafCertificates.relabel g42 DeferredCases.g96 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg96) (by decide)

def g41p2 : Rule (edge g41) :=
  labelled_rule g41 g33 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg33) (by exact @boundg42) (by decide) (by decide)

def g43 : Edges 6 := [(0,1), (2,1), (2,3), (2,4), (2,5)]

theorem boundg43 : Universal (edge g43) 10 :=
  LeafCertificates.relabel g43 NearLeaf.g21 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @NearLeaf.boundg21) (by decide)

def g41p6 : Rule (edge g41) :=
  labelled_rule g41 g35 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg35) (by exact @boundg43) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 14 :=
  by_window ([g41p2, g41p6] : List (Rule (edge g41))).get 14 2 5 (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 20 :=
  combine_pieces g40 g41 g32 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 11 (by exact @boundg41) (by exact @boundg32) (by decide) (by decide)

def g39p1 : Rule (edge g39) :=
  labelled_rule g39 g40 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @boundg40) (by exact @boundg1) (by decide) (by decide)

def g44 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (7,9), (11,10), (11,12), (11,13), (11,14), (15,11), (16,15), (17,15)]

def g45 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (6,5), (7,5)]

theorem boundg45 : Universal (edge g45) 12 :=
  LeafCertificates.relabel g45 PortBatch.g837 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg837) (by decide)

theorem boundg44 : Universal (edge g44) 22 :=
  combine_pieces g44 g27 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    18 12 (by exact @boundg27) (by exact @boundg45) (by decide) (by decide)

def g39p0 : Rule (edge g39) :=
  labelled_rule g39 g1 g44 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @boundg1) (by exact @boundg44) (by decide) (by decide)

theorem targetg39at36 : Universal (edge g39) 36 :=
  ScoreSeed.by_scores ([g39p1, g39p0] : List (Rule (edge g39))).get 36 16 21 (by decide) targetg39at36mid

theorem case5 : Universal (edge g39) 36 :=
  LeafCertificates.relabel g39 g39 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg39at36) (by decide)

def g46 : Edges 16 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (8,10), (12,11), (13,12), (13,14), (13,15)]

def targetg46at30grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg46at30mid : PortOrder.Middle (edge g46) 30 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g46) targetg46at30grade 30 13 17 {8}
    [(7,8,true,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (11,0,true,0), (3,2,true,0), (12,11,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (13,12,false,0), (14,13,true,0), (15,13,true,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g46) (edge g10) targetg46at30grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g47 : Edges 15 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (11,10), (12,11), (12,13), (12,14)]

def g48 : Edges 10 := [(0,5), (2,1), (2,3), (2,4), (6,5), (7,6), (7,8), (7,9)]

theorem boundg48 : Universal (edge g48) 12 :=
  LeafCertificates.relabel g48 SingleBranchCases.c7b9a91b3ed185f58 ([2, 4, 3, 5, 6, 1, 7, 0, 8, 9]).get false (by decide) (by decide) (by exact @SingleBranchCases.c2af4b64d9fd99651) (by decide)

theorem boundg47 : Universal (edge g47) 17 :=
  combine_pieces g47 g12 g48 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg12) (by exact @boundg48) (by decide) (by decide)

def g46p1 : Rule (edge g46) :=
  labelled_rule g46 g47 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg47) (by exact @boundg1) (by decide) (by decide)

def g49 : Edges 15 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (7,9), (11,10), (12,11), (12,13), (12,14)]

def g50 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg50 : Universal (edge g50) 7 :=
  LeafCertificates.relabel g50 g5 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg5) (by decide)

theorem boundg49 : Universal (edge g49) 18 :=
  combine_pieces g49 g27 g50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 7 (by exact @boundg27) (by exact @boundg50) (by decide) (by decide)

def g46p0 : Rule (edge g46) :=
  labelled_rule g46 g1 g49 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg1) (by exact @boundg49) (by decide) (by decide)

theorem targetg46at30 : Universal (edge g46) 30 :=
  ScoreSeed.by_scores ([g46p1, g46p0] : List (Rule (edge g46))).get 30 13 17 (by decide) targetg46at30mid

theorem case6 : Universal (edge g46) 30 :=
  LeafCertificates.relabel g46 g46 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg46at30) (by decide)

def g51 : Edges 17 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (8,10), (12,11), (12,13), (14,12), (14,15), (14,16)]

def targetg51at32grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg51at32mid : PortOrder.Middle (edge g51) 32 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g51) targetg51at32grade 32 14 17 {8}
    [(7,8,true,0), (9,8,true,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (11,0,true,0), (3,2,true,0), (12,11,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (14,12,false,0), (15,14,true,0), (16,14,true,0), (13,12,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g51) (edge g10) targetg51at32grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g52 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (7,9), (11,10), (11,12), (13,11), (13,14), (13,15)]

def g53 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg53 : Universal (edge g53) 8 :=
  LeafCertificates.relabel g53 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg52 : Universal (edge g52) 18 :=
  combine_pieces g52 g27 g53 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 8 (by exact @boundg27) (by exact @boundg53) (by decide) (by decide)

def g51p0 : Rule (edge g51) :=
  labelled_rule g51 g1 g52 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg52) (by decide) (by decide)

def g54 : Edges 16 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (11,10), (11,12), (13,11), (13,14), (13,15)]

def g55 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (4,5), (4,6)]

def g56 : Edges 6 := [(0,1), (2,1), (2,3)]

theorem boundg56 : Universal (edge g56) 6 :=
  LeafCertificates.relabel g56 PortBatch.g15 ([5, 2, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg15) (by decide)

def g55p4 : Rule (edge g55) :=
  labelled_rule g55 g1 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg56) (by decide) (by decide)

def g57 : Edges 3 := [(0,1)]

theorem boundg57 : Universal (edge g57) 3 :=
  LeafCertificates.relabel g57 DeferredCases.g82 ([2, 0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg82) (by decide)

def g55p2 : Rule (edge g55) :=
  labelled_rule g55 g20 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg20) (by exact @boundg57) (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 10 :=
  by_window ([g55p4, g55p2] : List (Rule (edge g55))).get 10 0 3 (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 18 :=
  combine_pieces g54 g55 g32 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 11 (by exact @boundg55) (by exact @boundg32) (by decide) (by decide)

def g51p1 : Rule (edge g51) :=
  labelled_rule g51 g54 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg54) (by exact @boundg1) (by decide) (by decide)

theorem targetg51at32 : Universal (edge g51) 32 :=
  ScoreSeed.by_scores ([g51p0, g51p1] : List (Rule (edge g51))).get 32 14 17 (by decide) targetg51at32mid

theorem case7 : Universal (edge g51) 32 :=
  LeafCertificates.relabel g51 g51 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg51at32) (by decide)

def g58 : Edges 18 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def targetg58at34grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0]).get

theorem targetg58at34mid : PortOrder.Middle (edge g58) 34 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g58) targetg58at34grade 34 15 19 {12}
    [(11,12,true,0), (15,12,false,0), (0,11,false,0), (16,15,true,0), (17,15,true,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,true,0), (10,8,true,0), (13,12,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g58) (edge g10) targetg58at34grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g59 : Edges 17 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (11,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g60 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (5,6), (5,7)]

def g60p2 : Rule (edge g60) :=
  labelled_rule g60 g20 g34 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg20) (by exact @boundg34) (by decide) (by decide)

def g61 : Edges 7 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg61 : Universal (edge g61) 8 :=
  LeafCertificates.relabel g61 PendantCases.g889 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg889) (by decide)

def g60p5 : Rule (edge g60) :=
  labelled_rule g60 g1 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg61) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 12 :=
  by_window ([g60p2, g60p5] : List (Rule (edge g60))).get 12 0 4 (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 19 :=
  combine_pieces g59 g60 g32 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 11 (by exact @boundg60) (by exact @boundg32) (by decide) (by decide)

def g58p1 : Rule (edge g58) :=
  labelled_rule g58 g59 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg59) (by exact @boundg1) (by decide) (by decide)

def g62 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (7,9), (11,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg62 : Universal (edge g62) 20 :=
  combine_pieces g62 g27 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    18 10 (by exact @boundg27) (by exact @boundg4) (by decide) (by decide)

def g58p0 : Rule (edge g58) :=
  labelled_rule g58 g1 g62 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg1) (by exact @boundg62) (by decide) (by decide)

theorem targetg58at34 : Universal (edge g58) 34 :=
  ScoreSeed.by_scores ([g58p1, g58p0] : List (Rule (edge g58))).get 34 15 19 (by decide) targetg58at34mid

theorem case8 : Universal (edge g58) 34 :=
  LeafCertificates.relabel g58 g58 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg58at34) (by decide)

def g63 : Edges 19 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def targetg63at36grade : Fin 19 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0]).get

theorem targetg63at36mid : PortOrder.Middle (edge g63) 36 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge g63) targetg63at36grade 36 16 21 {12}
    [(11,12,true,0), (13,12,true,0), (16,12,false,0), (0,11,false,0), (17,16,true,0), (18,16,true,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,true,0), (10,8,true,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g63) (edge g10) targetg63at36grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g64 : Edges 18 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (11,10), (11,12), (11,13), (11,14), (15,11), (15,16), (15,17)]

def g65 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,2), (6,7), (6,8)]

def g65p2 : Rule (edge g65) :=
  labelled_rule g65 g20 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg20) (by exact @boundg42) (by decide) (by decide)

def g66 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (2,5)]

theorem boundg66 : Universal (edge g66) 10 :=
  LeafCertificates.relabel g66 SingleBranchCases.c5558f43bd6e26bd7 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @SingleBranchCases.cf733e81921d71fd7) (by decide)

def g65p6 : Rule (edge g65) :=
  labelled_rule g65 g1 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg66) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 14 :=
  by_window ([g65p2, g65p6] : List (Rule (edge g65))).get 14 0 5 (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 20 :=
  combine_pieces g64 g65 g32 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 11 (by exact @boundg65) (by exact @boundg32) (by decide) (by decide)

def g63p1 : Rule (edge g63) :=
  labelled_rule g63 g64 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @boundg64) (by exact @boundg1) (by decide) (by decide)

def g67 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (7,9), (11,10), (11,12), (11,13), (11,14), (15,11), (15,16), (15,17)]

theorem boundg67 : Universal (edge g67) 22 :=
  combine_pieces g67 g27 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    18 12 (by exact @boundg27) (by exact @boundg8) (by decide) (by decide)

def g63p0 : Rule (edge g63) :=
  labelled_rule g63 g1 g67 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @boundg1) (by exact @boundg67) (by decide) (by decide)

theorem targetg63at36 : Universal (edge g63) 36 :=
  ScoreSeed.by_scores ([g63p1, g63p0] : List (Rule (edge g63))).get 36 16 21 (by decide) targetg63at36mid

theorem case9 : Universal (edge g63) 36 :=
  LeafCertificates.relabel g63 g63 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg63at36) (by decide)

def g68 : Edges 16 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (8,9), (8,10), (12,11), (13,12), (14,13), (15,13)]

def targetg68at30grade : Fin 16 → ℕ := ([0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg68at30mid : PortOrder.Middle (edge g68) 30 14 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g68) targetg68at30grade 30 14 15 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (9,8,true,0), (10,8,true,0), (13,12,false,0), (14,13,false,0), (15,13,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g68) (edge g10) targetg68at30grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g69 : Edges 15 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9), (11,10), (12,11), (13,12), (14,12)]

def g70 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9)]

def g71 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg70 : Universal (edge g70) 15 :=
  LeafCertificates.relabel g70 SingleBranchCases.c984fbe2bdbb875da ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @SingleBranchCases.c49165c70851ff5e1) (by decide)

theorem boundg71 : Universal (edge g71) 6 :=
  LeafCertificates.relabel g71 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg69 : Universal (edge g69) 16 :=
  combine_pieces g69 g70 g71 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    15 6 (by exact @boundg70) (by exact @boundg71) (by decide) (by decide)

def g68p0 : Rule (edge g68) :=
  labelled_rule g68 g1 g69 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg69) (by decide) (by decide)

def g72 : Edges 15 := [(0,1), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (8,9), (8,10), (12,11), (13,12), (14,12)]

def g73 : Edges 11 := [(0,1), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (8,9), (8,10)]

def g74 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg73 : Universal (edge g73) 16 :=
  LeafCertificates.relabel g73 SingleBranchCases.ce3bb414ec0b095d6 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @SingleBranchCases.ca18b6039a37ef18e) (by decide)

theorem boundg74 : Universal (edge g74) 5 :=
  LeafCertificates.relabel g74 NearLeaf.g142 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem boundg72 : Universal (edge g72) 16 :=
  combine_pieces g72 g73 g74 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    16 5 (by exact @boundg73) (by exact @boundg74) (by decide) (by decide)

def g68p11 : Rule (edge g68) :=
  labelled_rule g68 g72 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inr ()), .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg72) (by exact @boundg1) (by decide) (by decide)

theorem targetg68at30 : Universal (edge g68) 30 :=
  ScoreSeed.by_scores ([g68p0, g68p11] : List (Rule (edge g68))).get 30 14 15 (by decide) targetg68at30mid

theorem case10 : Universal (edge g68) 30 :=
  LeafCertificates.relabel g68 g68 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg68at30) (by decide)

def g75 : Edges 17 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (8,9), (8,10), (12,11), (12,13), (14,12), (15,14), (16,14)]

def targetg75at32grade : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg75at32mid : PortOrder.Middle (edge g75) 32 15 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g75) targetg75at32grade 32 15 17 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (9,8,true,0), (10,8,true,0), (14,12,false,0), (15,14,false,0), (16,14,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g75) (edge g10) targetg75at32grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g76 : Edges 16 := [(0,10), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g77 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg77 : Universal (edge g77) 8 :=
  LeafCertificates.relabel g77 g12 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg12) (by decide)

theorem boundg76 : Universal (edge g76) 17 :=
  combine_pieces g76 g77 g24 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg77) (by exact @boundg24) (by decide) (by decide)

def g75p1 : Rule (edge g75) :=
  labelled_rule g75 g76 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg76) (by exact @boundg1) (by decide) (by decide)

def g78 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9), (11,10), (11,12), (13,11), (14,13), (15,13)]

theorem boundg78 : Universal (edge g78) 18 :=
  combine_pieces g78 g70 g28 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    15 8 (by exact @boundg70) (by exact @boundg28) (by decide) (by decide)

def g75p0 : Rule (edge g75) :=
  labelled_rule g75 g1 g78 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg78) (by decide) (by decide)

theorem targetg75at32 : Universal (edge g75) 32 :=
  ScoreSeed.by_scores ([g75p1, g75p0] : List (Rule (edge g75))).get 32 15 17 (by decide) targetg75at32mid

theorem case11 : Universal (edge g75) 32 :=
  LeafCertificates.relabel g75 g75 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg75at32) (by decide)

def g79 : Edges 18 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg79at34grade : Fin 18 → ℕ := ([0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg79at34mid : PortOrder.Middle (edge g79) 34 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g79) targetg79at34grade 34 15 19 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (9,8,true,0), (10,8,true,0), (13,12,true,0), (15,12,false,0), (16,15,false,0), (17,15,false,0), (14,12,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g79) (edge g10) targetg79at34grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g80 : Edges 17 := [(0,10), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g81 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8)]

theorem boundg81 : Universal (edge g81) 11 :=
  LeafCertificates.relabel g81 NearLeaf.g145 ([0, 1, 2, 3, 8, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @NearLeaf.boundg145) (by decide)

theorem boundg80 : Universal (edge g80) 19 :=
  combine_pieces g80 g31 g81 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 11 (by exact @boundg31) (by exact @boundg81) (by decide) (by decide)

def g79p1 : Rule (edge g79) :=
  labelled_rule g79 g80 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg80) (by exact @boundg1) (by decide) (by decide)

def g82 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg82 : Universal (edge g82) 20 :=
  combine_pieces g82 g70 g38 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    15 10 (by exact @boundg70) (by exact @boundg38) (by decide) (by decide)

def g79p0 : Rule (edge g79) :=
  labelled_rule g79 g1 g82 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg1) (by exact @boundg82) (by decide) (by decide)

theorem targetg79at34 : Universal (edge g79) 34 :=
  ScoreSeed.by_scores ([g79p1, g79p0] : List (Rule (edge g79))).get 34 15 19 (by decide) targetg79at34mid

theorem case12 : Universal (edge g79) 34 :=
  LeafCertificates.relabel g79 g79 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg79at34) (by decide)

def g83 : Edges 16 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (8,9), (8,10), (12,11), (13,12), (13,14), (13,15)]

def targetg83at30grade : Fin 16 → ℕ := ([0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg83at30mid : PortOrder.Middle (edge g83) 30 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g83) targetg83at30grade 30 13 16 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (9,8,true,0), (10,8,true,0), (13,12,false,0), (14,13,true,0), (15,13,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g83) (edge g10) targetg83at30grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g84 : Edges 15 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9), (11,10), (12,11), (12,13), (12,14)]

theorem boundg84 : Universal (edge g84) 17 :=
  combine_pieces g84 g70 g50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    15 7 (by exact @boundg70) (by exact @boundg50) (by decide) (by decide)

def g83p0 : Rule (edge g83) :=
  labelled_rule g83 g1 g84 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg1) (by exact @boundg84) (by decide) (by decide)

def g85 : Edges 15 := [(0,10), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (11,10), (12,11), (12,13), (12,14)]

theorem boundg85 : Universal (edge g85) 17 :=
  combine_pieces g85 g77 g48 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg77) (by exact @boundg48) (by decide) (by decide)

def g83p1 : Rule (edge g83) :=
  labelled_rule g83 g85 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg85) (by exact @boundg1) (by decide) (by decide)

theorem targetg83at30 : Universal (edge g83) 30 :=
  ScoreSeed.by_scores ([g83p0, g83p1] : List (Rule (edge g83))).get 30 13 16 (by decide) targetg83at30mid

theorem case13 : Universal (edge g83) 30 :=
  LeafCertificates.relabel g83 g83 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg83at30) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow29
