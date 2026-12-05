import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren12
import Sumner_PortCases01
import Sumner_PortCases02
import Sumner_PortCases04
import Sumner_PortCases07
import Sumner_PortCases15
import Sumner_PureSites02
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer06x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow36
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (13,12), (14,13), (15,13)]

def roottargetg0at30 : Rooting (rev (edge g0)) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 3, 0, 7, 8, 8, 8, 2, 12, 13, 13]).get,([0, 1, 2, 3, 4, 4, 4, 1, 2, 3, 3, 3, 3, 4, 5, 5]).get,rfl,by decide,by decide,by decide⟩

theorem targetg0at30 : Universal (edge g0) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g0) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg0at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case0 : Universal (edge g0) 30 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg0at30) (by decide)

def g1 : Edges 17 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (12,13), (14,12), (15,14), (16,14)]

def roottargetg1at32 : Rooting (rev (edge g1)) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 3, 0, 7, 8, 8, 8, 2, 12, 12, 14, 14]).get,([0, 1, 2, 3, 4, 4, 4, 1, 2, 3, 3, 3, 3, 4, 4, 5, 5]).get,rfl,by decide,by decide,by decide⟩

theorem targetg1at32 : Universal (edge g1) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g1) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg1at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case1 : Universal (edge g1) 32 :=
  LeafCertificates.relabel g1 g1 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg1at32) (by decide)

def g2 : Edges 18 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g3 : Edges 0 := []

def g4 : Edges 17 := [(2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg3 : Universal (edge g3) 0 :=
  LeafCertificates.relabel g3 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

def g5 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g6 : Edges 6 := [(1,0), (1,2), (3,2), (4,2), (5,2)]

def g7 : Edges 3 := [(1,0), (2,0)]

def g8 : Edges 7 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg7 : Universal (edge g7) 4 :=
  LeafCertificates.relabel g7 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg8 : Universal (edge g8) 7 :=
  LeafCertificates.relabel g8 DeferredCases.g41 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @DeferredCases.boundg41) (by decide)

def g5p5 : Rule (edge g5) :=
  labelled_rule g5 g7 g8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

def g9 : Edges 10 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g10 : Edges 6 := [(1,0), (2,1), (3,1)]

theorem boundg10 : Universal (edge g10) 6 :=
  LeafCertificates.relabel g10 PortBatch.g389 ([1, 0, 4, 5, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg389) (by decide)

def g9p4 : Rule (edge g9) :=
  labelled_rule g9 g7 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg7) (by exact @boundg10) (by decide) (by decide)

def g11 : Edges 2 := []

def g12 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg11 : Universal (edge g11) 2 :=
  LeafCertificates.relabel g11 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg12 : Universal (edge g12) 10 :=
  LeafCertificates.relabel g12 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

def g9p1 : Rule (edge g9) :=
  labelled_rule g9 g11 g12 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 10 (by exact @boundg11) (by exact @boundg12) (by decide) (by decide)

def g13 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (8,7)]

def g14 : Edges 2 := [(1,0)]

theorem boundg14 : Universal (edge g14) 2 :=
  LeafCertificates.relabel g14 DeferredCases.g3 ([1, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

def g13p4 : Rule (edge g13) :=
  labelled_rule g13 g14 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg14) (by exact @boundg10) (by decide) (by decide)

def g15 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3), (7,6)]

def g16 : Edges 5 := [(1,0), (2,1)]

theorem boundg16 : Universal (edge g16) 5 :=
  LeafCertificates.relabel g16 PortBatch.g393 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg393) (by decide)

def g15p3 : Rule (edge g15) :=
  labelled_rule g15 g14 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg14) (by exact @boundg16) (by decide) (by decide)

def g17 : Edges 1 := []

def g18 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (5,4)]

theorem boundg17 : Universal (edge g17) 1 :=
  LeafCertificates.relabel g17 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

theorem boundg18 : Universal (edge g18) 8 :=
  LeafCertificates.relabel g18 PortBatch.g119 ([2, 1, 3, 4, 0, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

def g15p1 : Rule (edge g15) :=
  labelled_rule g15 g17 g18 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 8 (by exact @boundg17) (by exact @boundg18) (by decide) (by decide)

def g19 : Edges 7 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3)]

theorem boundg19 : Universal (edge g19) 9 :=
  LeafCertificates.relabel g19 PortBatch.g392 ([1, 0, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg392) (by decide)

def g15p7 : Rule (edge g15) :=
  labelled_rule g15 g3 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ())]).get
    0 9 (by exact @boundg3) (by exact @boundg19) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 10 :=
  by_window ([g15p3, g15p1, g15p7] : List (Rule (edge g15))).get 10 0 5 (by decide) (by decide)

def g13p2 : Rule (edge g13) :=
  labelled_rule g13 g3 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg3) (by exact @boundg15) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 12 :=
  by_window ([g13p4, g13p2] : List (Rule (edge g13))).get 12 0 6 (by decide) (by decide)

def g9p8 : Rule (edge g9) :=
  labelled_rule g9 g3 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg13) (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 14 :=
  by_window ([g9p4, g9p1, g9p8] : List (Rule (edge g9))).get 14 0 6 (by decide) (by decide)

def g5p2 : Rule (edge g5) :=
  labelled_rule g5 g3 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg3) (by exact @boundg9) (by decide) (by decide)

def g20 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

theorem boundg20 : Universal (edge g20) 12 :=
  LeafCertificates.relabel g20 SingleBranchCases.cd6549060a0192647 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @SingleBranchCases.ca31f54ecd36a256c) (by decide)

def g5p8 : Rule (edge g5) :=
  labelled_rule g5 g11 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 12 (by exact @boundg11) (by exact @boundg20) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 16 :=
  by_window ([g5p5, g5p2, g5p8] : List (Rule (edge g5))).get 16 0 7 (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 10 :=
  LeafCertificates.relabel g6 NearLeaf.g21 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @NearLeaf.boundg21) (by decide)

theorem boundg4 : Universal (edge g4) 21 :=
  combine_pieces g4 g5 g6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 10 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g2p1 : Rule (edge g2) :=
  labelled_rule g2 g3 g4 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g21 : Edges 11 := [(1,0), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7)]

theorem boundg21 : Universal (edge g21) 13 :=
  LeafCertificates.relabel g21 PureSites.g156 ([1, 0, 8, 7, 9, 10, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg156) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g2) :=
  PortOrder.labelled g2 (PortOrder.four 3 2 11 0) (PortOrder.four 4 2 13 0) (PortOrder.four 4 16 16 0)
    (PortOrder.forests g7 g11 g21 g3) (PortOrder.four_bounds g7 g11 g21 g3 (by exact @boundg7) (by exact @boundg11) (by exact @boundg21) (by exact @boundg3))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g7 g11 g21 g3) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg2at34 : Universal (edge g2) 34 :=
  PortOrder.by_crossing ([g2p1] : List (Rule (edge g2))).get ([a0] : List (PortOrder.Rule (edge g2))).get 34 17 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g2) 34 :=
  LeafCertificates.relabel g2 g2 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg2at34) (by decide)

def g22 : Edges 16 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (13,12), (13,14), (13,15)]

def targetg22at30grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem targetg22at30mid : PortOrder.Middle (edge g22) 30 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g22) targetg22at30grade 30 13 17 {13}
    [(12,13,true,0), (2,12,true,0), (1,2,false,0), (3,2,false,0), (0,1,true,0), (4,3,false,0), (5,3,false,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (6,3,false,0), (14,13,true,0), (15,13,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g22) (edge g17) targetg22at30grade {13} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg17) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g23 : Edges 15 := [(1,0), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (12,11), (12,13), (12,14)]

def g24 : Edges 7 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3)]

def g25 : Edges 8 := [(1,0), (2,0), (3,0), (5,4), (5,6), (5,7)]

theorem boundg24 : Universal (edge g24) 12 :=
  LeafCertificates.relabel g24 NearLeaf.g50 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @NearLeaf.boundg50) (by decide)

theorem boundg25 : Universal (edge g25) 10 :=
  LeafCertificates.relabel g25 PureSites.g1989 ([5, 4, 6, 7, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg1989) (by decide)

theorem boundg23 : Universal (edge g23) 17 :=
  combine_pieces g23 g24 g25 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7]).get
    12 10 (by exact @boundg24) (by exact @boundg25) (by decide) (by decide)

def g22p2 : Rule (edge g22) :=
  labelled_rule g22 g23 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg23) (by exact @boundg3) (by decide) (by decide)

def g26 : Edges 15 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (8,7), (9,7), (10,7), (11,2), (12,11), (12,13), (12,14)]

def g27 : Edges 11 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,2), (8,7), (8,9), (8,10)]

def g28 : Edges 4 := [(1,0), (2,0), (3,0)]

def g29 : Edges 11 := [(0,1), (2,1), (2,3), (2,7), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8)]

noncomputable def middle0grade : Fin 11 → ℕ := ([0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g29) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g29) middle0grade 18 8 9 {3}
    [(2,3,false,0), (4,3,true,0), (1,2,true,0), (7,2,true,0), (0,1,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g29) (edge g17) middle0grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg17) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g30 : Edges 10 := [(1,0), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9)]

def g31 : Edges 6 := [(1,0), (3,2), (3,4), (3,5)]

theorem boundg28 : Universal (edge g28) 6 :=
  LeafCertificates.relabel g28 DeferredCases.g6 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg31 : Universal (edge g31) 6 :=
  LeafCertificates.relabel g31 NearLeaf.g44 ([0, 5, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg44) (by decide)

theorem boundg30 : Universal (edge g30) 10 :=
  combine_pieces g30 g28 g31 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 6 (by exact @boundg28) (by exact @boundg31) (by decide) (by decide)

def g27p2 : Rule (edge g27) :=
  labelled_rule g27 g30 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg30) (by exact @boundg3) (by decide) (by decide)

def g32 : Edges 10 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,2)]

def g33 : Edges 8 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,2)]

theorem boundg33 : Universal (edge g33) 11 :=
  LeafCertificates.relabel g33 SingleBranchCases.c0b05aa3b96df34d5 ([7, 1, 2, 3, 4, 5, 6, 0]).get false (by decide) (by decide) (by exact @SingleBranchCases.c0c26879a84d394bb) (by decide)

theorem boundg32 : Universal (edge g32) 11 :=
  combine_pieces g32 g33 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg33) (by exact @boundg11) (by decide) (by decide)

def g27p8 : Rule (edge g27) :=
  labelled_rule g27 g3 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg3) (by exact @boundg32) (by decide) (by decide)

def g34 : Edges 3 := []

def g35 : Edges 7 := [(1,0), (1,2), (3,2), (4,3), (4,5), (4,6)]

theorem boundg34 : Universal (edge g34) 3 :=
  LeafCertificates.relabel g34 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

theorem boundg35 : Universal (edge g35) 10 :=
  LeafCertificates.relabel g35 PureSites.g137 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg137) (by decide)

def g27p3 : Rule (edge g27) :=
  labelled_rule g27 g34 g35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @boundg34) (by exact @boundg35) (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 18 :=
  ScoreSeed.by_scores ([g27p2, g27p8, g27p3] : List (Rule (edge g27))).get 18 8 9 (by decide) (PortOrder.turn_middle (D:=edge g27) (E:=edge g29) (by decide) middle0 (by decide))

theorem boundg26 : Universal (edge g26) 18 :=
  combine_pieces g26 g27 g28 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @boundg27) (by exact @boundg28) (by decide) (by decide)

def g22p7 : Rule (edge g22) :=
  labelled_rule g22 g3 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg3) (by exact @boundg26) (by decide) (by decide)

theorem targetg22at30 : Universal (edge g22) 30 :=
  ScoreSeed.by_scores ([g22p2, g22p7] : List (Rule (edge g22))).get 30 13 17 (by decide) targetg22at30mid

theorem case3 : Universal (edge g22) 30 :=
  LeafCertificates.relabel g22 g22 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg22at30) (by decide)

def g36 : Edges 17 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (12,13), (14,12), (14,15), (14,16)]

def targetg36at32grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]).get

theorem targetg36at32mid : PortOrder.Middle (edge g36) 32 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g36) targetg36at32grade 32 14 19 {14}
    [(12,14,true,0), (2,12,true,0), (1,2,false,0), (3,2,false,0), (0,1,true,0), (4,3,false,0), (5,3,false,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (6,3,false,0), (15,14,true,0), (13,12,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g36) (edge g17) targetg36at32grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @boundg17) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g37 : Edges 16 := [(1,0), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (11,12), (13,11), (13,14), (13,15)]

def g38 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (6,7), (6,8)]

theorem boundg38 : Universal (edge g38) 11 :=
  LeafCertificates.relabel g38 PureSites.g1363 ([6, 5, 7, 8, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1363) (by decide)

theorem boundg37 : Universal (edge g37) 18 :=
  combine_pieces g37 g24 g38 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 11 (by exact @boundg24) (by exact @boundg38) (by decide) (by decide)

def g36p2 : Rule (edge g36) :=
  labelled_rule g36 g37 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg37) (by exact @boundg3) (by decide) (by decide)

def g39 : Edges 16 := [(2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g40 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g41 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6)]

theorem boundg41 : Universal (edge g41) 10 :=
  LeafCertificates.relabel g41 SingleBranchCases.c81d5432ff34a94c6 ([2, 3, 4, 5, 6, 1, 0, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.ca4980fadb163d9d1) (by decide)

def g40p7 : Rule (edge g40) :=
  labelled_rule g40 g3 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg41) (by decide) (by decide)

def g42 : Edges 3 := [(0,1), (0,2)]

def g43 : Edges 6 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg42 : Universal (edge g42) 4 :=
  LeafCertificates.relabel g42 g7 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg7) (by decide)

theorem boundg43 : Universal (edge g43) 7 :=
  LeafCertificates.relabel g43 DeferredCases.g37 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @DeferredCases.boundg37) (by decide)

def g40p5 : Rule (edge g40) :=
  labelled_rule g40 g42 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg42) (by exact @boundg43) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 14 :=
  by_window ([g40p7, g40p5] : List (Rule (edge g40))).get 14 0 7 (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 20 :=
  combine_pieces g39 g6 g40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    10 14 (by exact @boundg6) (by exact @boundg40) (by decide) (by decide)

def g36p1 : Rule (edge g36) :=
  labelled_rule g36 g3 g39 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg3) (by exact @boundg39) (by decide) (by decide)

theorem targetg36at32 : Universal (edge g36) 32 :=
  ScoreSeed.by_scores ([g36p2, g36p1] : List (Rule (edge g36))).get 32 14 19 (by decide) targetg36at32mid

theorem case4 : Universal (edge g36) 32 :=
  LeafCertificates.relabel g36 g36 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg36at32) (by decide)

def g44 : Edges 18 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g45 : Edges 17 := [(2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g46 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g46p5 : Rule (edge g46) :=
  labelled_rule g46 g42 g8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg42) (by exact @boundg8) (by decide) (by decide)

def g47 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

theorem boundg47 : Universal (edge g47) 12 :=
  LeafCertificates.relabel g47 SingleBranchCases.cd50f6dae879f4de5 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @SingleBranchCases.caf3c2f7d500c7960) (by decide)

def g46p8 : Rule (edge g46) :=
  labelled_rule g46 g3 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg3) (by exact @boundg47) (by decide) (by decide)

def g48 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg48 : Universal (edge g48) 10 :=
  LeafCertificates.relabel g48 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

def g46p1 : Rule (edge g46) :=
  labelled_rule g46 g34 g48 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @boundg34) (by exact @boundg48) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 15 :=
  by_window ([g46p5, g46p8, g46p1] : List (Rule (edge g46))).get 15 0 7 (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 21 :=
  combine_pieces g45 g6 g46 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    10 15 (by exact @boundg6) (by exact @boundg46) (by decide) (by decide)

def g44p1 : Rule (edge g44) :=
  labelled_rule g44 g3 g45 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @boundg3) (by exact @boundg45) (by decide) (by decide)

noncomputable def a1roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g44) :=
  PortOrder.labelled g44 (PortOrder.four 3 2 11 0) (PortOrder.four 4 2 13 0) (PortOrder.four 4 16 16 0)
    (PortOrder.forests g42 g11 g21 g3) (PortOrder.four_bounds g42 g11 g21 g3 (by exact @boundg42) (by exact @boundg11) (by exact @boundg21) (by exact @boundg3))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g44.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g42 g11 g21 g3) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg44at34 : Universal (edge g44) 34 :=
  PortOrder.by_crossing ([g44p1] : List (Rule (edge g44))).get ([a1] : List (PortOrder.Rule (edge g44))).get 34 17 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g44) 34 :=
  LeafCertificates.relabel g44 g44 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg44at34) (by decide)

def g49 : Edges 16 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (8,9), (8,10), (8,11), (12,1), (13,12), (14,13), (15,13)]

def targetg49at30grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg49at30mid : PortOrder.Middle (edge g49) 30 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g49) targetg49at30grade 30 14 17 {8}
    [(7,8,true,0), (9,8,true,0), (0,7,false,0), (1,0,true,0), (2,1,false,0), (12,1,false,0), (3,2,true,0), (13,12,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (14,13,false,0), (15,13,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g49) (edge g17) targetg49at30grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg17) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g50 : Edges 15 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (12,11), (13,12), (14,12)]

def g51 : Edges 6 := [(0,1), (2,1), (2,3), (2,4), (2,5)]

def g52 : Edges 9 := [(0,1), (2,1), (3,1), (4,1), (6,5), (7,6), (8,6)]

theorem boundg51 : Universal (edge g51) 10 :=
  LeafCertificates.relabel g51 g6 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg6) (by decide)

theorem boundg52 : Universal (edge g52) 10 :=
  LeafCertificates.relabel g52 PureSites.g1194 ([3, 2, 4, 5, 6, 7, 0, 1, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg1194) (by decide)

theorem boundg50 : Universal (edge g50) 16 :=
  combine_pieces g50 g51 g52 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 5, .inr 6, .inr 7, .inr 8]).get
    10 10 (by exact @boundg51) (by exact @boundg52) (by decide) (by decide)

def g49p1 : Rule (edge g49) :=
  labelled_rule g49 g50 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg50) (by exact @boundg3) (by decide) (by decide)

def g53 : Edges 15 := [(1,0), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,0), (12,11), (13,12), (14,12)]

def g54 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,7), (9,7)]

def g55 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

def g56 : Edges 10 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (7,8), (7,9)]

noncomputable def middle1grade : Fin 10 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 8, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g56) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g56) middle1grade 17 7 8 {7}
    [(6,7,false,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,true,0), (9,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g56) (edge g17) middle1grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg17) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g57 : Edges 9 := [(1,0), (5,0), (6,5), (7,6), (8,6)]

theorem boundg57 : Universal (edge g57) 9 :=
  LeafCertificates.relabel g57 SingleBranchCases.c0c55b190286fd888 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.ca25c2c45eb76bd83) (by decide)

def g54p2 : Rule (edge g54) :=
  labelled_rule g54 g57 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg57) (by exact @boundg3) (by decide) (by decide)

def g58 : Edges 9 := [(2,1), (3,1), (4,1), (5,0), (6,5), (7,6), (8,6)]

theorem boundg58 : Universal (edge g58) 10 :=
  LeafCertificates.relabel g58 PilotChildren.g462 ([7, 3, 4, 5, 6, 0, 1, 2, 8]).get true (by decide) (by decide) (by exact @PilotChildren.boundg462) (by decide)

def g54p1 : Rule (edge g54) :=
  labelled_rule g54 g3 g58 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg58) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 17 :=
  ScoreSeed.by_scores ([g54p2, g54p1] : List (Rule (edge g54))).get 17 8 9 (by decide) (PortOrder.turn_middle (D:=edge g54) (E:=edge g56) (by decide) middle1 (by decide))

theorem boundg55 : Universal (edge g55) 8 :=
  LeafCertificates.relabel g55 DeferredCases.g20 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg20) (by decide)

theorem boundg53 : Universal (edge g53) 18 :=
  combine_pieces g53 g54 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 8 (by exact @boundg54) (by exact @boundg55) (by decide) (by decide)

def g49p0 : Rule (edge g49) :=
  labelled_rule g49 g3 g53 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg3) (by exact @boundg53) (by decide) (by decide)

theorem targetg49at30 : Universal (edge g49) 30 :=
  ScoreSeed.by_scores ([g49p1, g49p0] : List (Rule (edge g49))).get 30 14 17 (by decide) targetg49at30mid

theorem case6 : Universal (edge g49) 30 :=
  LeafCertificates.relabel g49 g49 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg49at30) (by decide)

def g59 : Edges 17 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (8,9), (8,10), (8,11), (12,1), (12,13), (14,12), (15,14), (16,14)]

def targetg59at32grade : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg59at32mid : PortOrder.Middle (edge g59) 32 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g59) targetg59at32grade 32 15 18 {3}
    [(2,3,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (1,2,true,0), (0,1,false,0), (12,1,false,0), (7,0,true,0), (14,12,false,0), (8,7,false,0), (15,14,false,0), (16,14,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g59) (edge g17) targetg59at32grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg17) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g60 : Edges 16 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,12), (13,11), (14,13), (15,13)]

def g61 : Edges 10 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,5), (8,7), (9,7)]

def g62 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]

def g63 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg62 : Universal (edge g62) 8 :=
  LeafCertificates.relabel g62 g55 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg55) (by decide)

theorem boundg63 : Universal (edge g63) 6 :=
  LeafCertificates.relabel g63 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg61 : Universal (edge g61) 11 :=
  combine_pieces g61 g62 g63 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 6 (by exact @boundg62) (by exact @boundg63) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 17 :=
  combine_pieces g60 g51 g61 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    10 11 (by exact @boundg51) (by exact @boundg61) (by decide) (by decide)

def g59p1 : Rule (edge g59) :=
  labelled_rule g59 g60 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg60) (by exact @boundg3) (by decide) (by decide)

def g64 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g65 : Edges 11 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,6), (9,8), (10,8)]

noncomputable def middle2grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g65) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g65) middle2grade 18 8 9 {6}
    [(0,6,true,0), (8,6,false,0), (1,0,false,0), (9,8,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (10,8,false,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g65) (edge g17) middle2grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg17) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g66 : Edges 10 := [(1,0), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g67 : Edges 7 := [(1,0), (2,0), (2,3), (4,2), (5,4), (6,4)]

theorem boundg67 : Universal (edge g67) 8 :=
  LeafCertificates.relabel g67 SingleBranchCases.c927cb0b667b04fdf ([2, 3, 0, 1, 4, 5, 6]).get false (by decide) (by decide) (by exact @SingleBranchCases.cdff3f0aed8129e77) (by decide)

theorem boundg66 : Universal (edge g66) 10 :=
  combine_pieces g66 g67 g34 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg67) (by exact @boundg34) (by decide) (by decide)

def g65p2 : Rule (edge g65) :=
  labelled_rule g65 g66 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg66) (by exact @boundg3) (by decide) (by decide)

def g68 : Edges 10 := [(2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g69 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

theorem boundg69 : Universal (edge g69) 8 :=
  LeafCertificates.relabel g69 PortBatch.g847 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg68 : Universal (edge g68) 12 :=
  combine_pieces g68 g69 g28 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg69) (by exact @boundg28) (by decide) (by decide)

def g65p1 : Rule (edge g65) :=
  labelled_rule g65 g3 g68 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg3) (by exact @boundg68) (by decide) (by decide)

def g70 : Edges 7 := [(1,0), (1,2), (3,2), (4,2), (5,2)]

theorem boundg70 : Universal (edge g70) 10 :=
  LeafCertificates.relabel g70 NearLeaf.g20 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @NearLeaf.boundg20) (by decide)

def g65p6 : Rule (edge g65) :=
  labelled_rule g65 g7 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg7) (by exact @boundg70) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 18 :=
  ScoreSeed.by_scores ([g65p2, g65p1, g65p6] : List (Rule (edge g65))).get 18 8 9 (by decide) middle2

theorem boundg64 : Universal (edge g64) 19 :=
  combine_pieces g64 g65 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 8 (by exact @boundg65) (by exact @boundg55) (by decide) (by decide)

def g59p0 : Rule (edge g59) :=
  labelled_rule g59 g3 g64 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @boundg3) (by exact @boundg64) (by decide) (by decide)

theorem targetg59at32 : Universal (edge g59) 32 :=
  ScoreSeed.by_scores ([g59p1, g59p0] : List (Rule (edge g59))).get 32 15 18 (by decide) targetg59at32mid

theorem case7 : Universal (edge g59) 32 :=
  LeafCertificates.relabel g59 g59 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg59at32) (by decide)

def g71 : Edges 18 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (8,9), (8,10), (8,11), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g72 : Edges 11 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10)]

theorem boundg72 : Universal (edge g72) 14 :=
  LeafCertificates.relabel g72 SingleBranchCases.c02eb9aa4a745753a ([1, 4, 3, 5, 6, 7, 2, 0, 8, 9, 10]).get false (by decide) (by decide) (by exact @SingleBranchCases.ca9a677ab2725dde1) (by decide)

noncomputable def a2roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g71) :=
  PortOrder.labelled g71 (PortOrder.four 3 2 11 0) (PortOrder.four 4 2 14 0) (PortOrder.four 15 16 14 0)
    (PortOrder.forests g7 g11 g72 g3) (PortOrder.four_bounds g7 g11 g72 g3 (by exact @boundg7) (by exact @boundg11) (by exact @boundg72) (by exact @boundg3))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g71.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g7 g11 g72 g3) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g73 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g74 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg74 : Universal (edge g74) 8 :=
  LeafCertificates.relabel g74 g69 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg69) (by decide)

theorem boundg73 : Universal (edge g73) 14 :=
  combine_pieces g73 g51 g74 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 8 (by exact @boundg51) (by exact @boundg74) (by decide) (by decide)

noncomputable def a3roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g71) :=
  PortOrder.labelled g71 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 14 0) (PortOrder.four 0 18 14 0)
    (PortOrder.forests g3 g28 g73 g3) (PortOrder.four_bounds g3 g28 g73 g3 (by exact @boundg3) (by exact @boundg28) (by exact @boundg73) (by exact @boundg3))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g71.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g28 g73 g3) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg71at34 : Universal (edge g71) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g71))).get ([a2, a3] : List (PortOrder.Rule (edge g71))).get 34 17 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g71) 34 :=
  LeafCertificates.relabel g71 g71 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg71at34) (by decide)

def g75 : Edges 19 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (8,9), (8,10), (8,11), (12,1), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g76 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9), (10,6), (11,10), (12,10)]

def g77 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

theorem boundg77 : Universal (edge g77) 10 :=
  LeafCertificates.relabel g77 g12 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg12) (by decide)

theorem boundg76 : Universal (edge g76) 16 :=
  combine_pieces g76 g51 g77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    10 10 (by exact @boundg51) (by exact @boundg77) (by decide) (by decide)

noncomputable def a4roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g75) :=
  PortOrder.labelled g75 (PortOrder.four 0 4 13 0) (PortOrder.four 0 6 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests g3 g28 g76 g3) (PortOrder.four_bounds g3 g28 g76 g3 (by exact @boundg3) (by exact @boundg28) (by exact @boundg76) (by exact @boundg3))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g75.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g28 g76 g3) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a5roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g75) :=
  PortOrder.labelled g75 (PortOrder.four 3 3 11 0) (PortOrder.four 4 3 14 0) (PortOrder.four 4 17 17 0)
    (PortOrder.forests g7 g34 g72 g3) (PortOrder.four_bounds g7 g34 g72 g3 (by exact @boundg7) (by exact @boundg34) (by exact @boundg72) (by exact @boundg3))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g75.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g7 g34 g72 g3) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg75at36 : Universal (edge g75) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g75))).get ([a4, a5] : List (PortOrder.Rule (edge g75))).get 36 18 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g75) 36 :=
  LeafCertificates.relabel g75 g75 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg75at36) (by decide)

def g78 : Edges 16 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (8,9), (8,10), (8,11), (12,1), (13,12), (13,14), (13,15)]

theorem case10 : Universal (edge g78) 30 :=
  LeafCertificates.relabel g78 SingleBranchCases.c812a9586857f1bb6 ([1, 2, 3, 4, 5, 6, 7, 12, 0, 13, 14, 15, 8, 9, 10, 11]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.ce85ddc6314f133f6) (by decide)

def g79 : Edges 17 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (8,9), (8,10), (8,11), (12,1), (12,13), (14,12), (14,15), (14,16)]

def targetg79at32grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg79at32mid : PortOrder.Middle (edge g79) 32 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g79) targetg79at32grade 32 14 18 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (0,7,false,0), (1,0,true,0), (2,1,false,0), (12,1,false,0), (3,2,true,0), (14,12,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (15,14,true,0), (16,14,true,0), (13,12,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g79) (edge g17) targetg79at32grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg17) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g80 : Edges 16 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,12), (13,11), (13,14), (13,15)]

def g81 : Edges 10 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,5), (7,8), (7,9)]

theorem boundg81 : Universal (edge g81) 12 :=
  LeafCertificates.relabel g81 SingleBranchCases.c13819a047b221c28 ([6, 0, 7, 8, 9, 2, 1, 3, 4, 5]).get true (by decide) (by decide) (by exact @SingleBranchCases.ca5ecd6471b12721d) (by decide)

theorem boundg80 : Universal (edge g80) 18 :=
  combine_pieces g80 g51 g81 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    10 12 (by exact @boundg51) (by exact @boundg81) (by decide) (by decide)

def g79p1 : Rule (edge g79) :=
  labelled_rule g79 g80 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg80) (by exact @boundg3) (by decide) (by decide)

def g82 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g83 : Edges 11 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,6), (8,9), (8,10)]

noncomputable def middle3grade : Fin 11 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g83) 19 9 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g83) middle3grade 19 9 9 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,true,0), (6,0,false,0), (8,6,false,0), (9,8,true,0), (10,8,true,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g83) (edge g17) middle3grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg17) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g84 : Edges 10 := [(1,0), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g85 : Edges 7 := [(1,0), (2,0), (2,3), (4,2), (4,5), (4,6)]

def g86 : Edges 6 := [(1,0), (2,0), (2,3)]

theorem boundg86 : Universal (edge g86) 6 :=
  LeafCertificates.relabel g86 PortBatch.g15 ([2, 5, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg15) (by decide)

def g85p4 : Rule (edge g85) :=
  labelled_rule g85 g3 g86 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg86) (by decide) (by decide)

def g87 : Edges 3 := [(1,0)]

theorem boundg87 : Universal (edge g87) 3 :=
  LeafCertificates.relabel g87 DeferredCases.g82 ([0, 2, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg82) (by decide)

def g85p2 : Rule (edge g85) :=
  labelled_rule g85 g42 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg42) (by exact @boundg87) (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 10 :=
  by_window ([g85p4, g85p2] : List (Rule (edge g85))).get 10 0 3 (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 10 :=
  combine_pieces g84 g85 g34 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @boundg85) (by exact @boundg34) (by decide) (by decide)

def g83p2 : Rule (edge g83) :=
  labelled_rule g83 g84 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg84) (by exact @boundg3) (by decide) (by decide)

def g88 : Edges 10 := [(2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g89 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg89 : Universal (edge g89) 8 :=
  LeafCertificates.relabel g89 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg88 : Universal (edge g88) 12 :=
  combine_pieces g88 g89 g28 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg89) (by exact @boundg28) (by decide) (by decide)

def g83p1 : Rule (edge g83) :=
  labelled_rule g83 g3 g88 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg3) (by exact @boundg88) (by decide) (by decide)

def g83p6 : Rule (edge g83) :=
  labelled_rule g83 g42 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg42) (by exact @boundg70) (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 19 :=
  ScoreSeed.by_scores ([g83p2, g83p1, g83p6] : List (Rule (edge g83))).get 19 9 9 (by decide) middle3

theorem boundg82 : Universal (edge g82) 19 :=
  combine_pieces g82 g83 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 8 (by exact @boundg83) (by exact @boundg55) (by decide) (by decide)

def g79p0 : Rule (edge g79) :=
  labelled_rule g79 g3 g82 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @boundg3) (by exact @boundg82) (by decide) (by decide)

theorem targetg79at32 : Universal (edge g79) 32 :=
  ScoreSeed.by_scores ([g79p1, g79p0] : List (Rule (edge g79))).get 32 14 18 (by decide) targetg79at32mid

theorem case11 : Universal (edge g79) 32 :=
  LeafCertificates.relabel g79 g79 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg79at32) (by decide)

def g90 : Edges 18 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (8,9), (8,10), (8,11), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

noncomputable def a6roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g90) :=
  PortOrder.labelled g90 (PortOrder.four 3 2 11 0) (PortOrder.four 4 2 14 0) (PortOrder.four 15 16 14 0)
    (PortOrder.forests g42 g11 g72 g3) (PortOrder.four_bounds g42 g11 g72 g3 (by exact @boundg42) (by exact @boundg11) (by exact @boundg72) (by exact @boundg3))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g90.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g42 g11 g72 g3) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g91 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g92 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg92 : Universal (edge g92) 8 :=
  LeafCertificates.relabel g92 g89 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg89) (by decide)

theorem boundg91 : Universal (edge g91) 14 :=
  combine_pieces g91 g51 g92 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 8 (by exact @boundg51) (by exact @boundg92) (by decide) (by decide)

noncomputable def a7roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g90) :=
  PortOrder.labelled g90 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 14 0) (PortOrder.four 0 18 14 0)
    (PortOrder.forests g3 g28 g91 g3) (PortOrder.four_bounds g3 g28 g91 g3 (by exact @boundg3) (by exact @boundg28) (by exact @boundg91) (by exact @boundg3))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g90.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g28 g91 g3) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg90at34 : Universal (edge g90) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g90))).get ([a6, a7] : List (PortOrder.Rule (edge g90))).get 34 17 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g90) 34 :=
  LeafCertificates.relabel g90 g90 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg90at34) (by decide)

def g93 : Edges 19 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (8,9), (8,10), (8,11), (12,1), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g94 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9), (10,6), (10,11), (10,12)]

def g95 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

theorem boundg95 : Universal (edge g95) 10 :=
  LeafCertificates.relabel g95 g48 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg48) (by decide)

theorem boundg94 : Universal (edge g94) 16 :=
  combine_pieces g94 g51 g95 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    10 10 (by exact @boundg51) (by exact @boundg95) (by decide) (by decide)

noncomputable def a8roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g93) :=
  PortOrder.labelled g93 (PortOrder.four 0 4 13 0) (PortOrder.four 0 6 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests g3 g28 g94 g3) (PortOrder.four_bounds g3 g28 g94 g3 (by exact @boundg3) (by exact @boundg28) (by exact @boundg94) (by exact @boundg3))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g93.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g28 g94 g3) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a9roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g93) :=
  PortOrder.labelled g93 (PortOrder.four 3 3 11 0) (PortOrder.four 4 3 14 0) (PortOrder.four 4 17 17 0)
    (PortOrder.forests g42 g34 g72 g3) (PortOrder.four_bounds g42 g34 g72 g3 (by exact @boundg42) (by exact @boundg34) (by exact @boundg72) (by exact @boundg3))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g93.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g42 g34 g72 g3) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg93at36 : Universal (edge g93) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g93))).get ([a8, a9] : List (PortOrder.Rule (edge g93))).get 36 18 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g93) 36 :=
  LeafCertificates.relabel g93 g93 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg93at36) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow36
