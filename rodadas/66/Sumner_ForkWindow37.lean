import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer03x03
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren20
import Sumner_PilotChildren23
import Sumner_PortCases01
import Sumner_PortCases15
import Sumner_PortPilotPieces
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow37
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (9,8), (10,8), (11,8), (12,1), (13,12), (14,13), (15,13)]

def roottargetg0at30 : Rooting (rev (edge g0)) :=
  ⟨1,([1, 1, 1, 2, 3, 3, 3, 0, 7, 8, 8, 8, 1, 12, 13, 13]).get,([1, 0, 1, 2, 3, 3, 3, 2, 3, 4, 4, 4, 1, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem targetg0at30 : Universal (edge g0) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g0) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg0at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case0 : Universal (edge g0) 30 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg0at30) (by decide)

def g1 : Edges 17 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (9,8), (10,8), (11,8), (12,1), (12,13), (14,12), (15,14), (16,14)]

def roottargetg1at32 : Rooting (rev (edge g1)) :=
  ⟨1,([1, 1, 1, 2, 3, 3, 3, 0, 7, 8, 8, 8, 1, 12, 12, 14, 14]).get,([1, 0, 1, 2, 3, 3, 3, 2, 3, 4, 4, 4, 1, 2, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem targetg1at32 : Universal (edge g1) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g1) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg1at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case1 : Universal (edge g1) 32 :=
  LeafCertificates.relabel g1 g1 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg1at32) (by decide)

def g2 : Edges 18 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (9,8), (10,8), (11,8), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g3 : Edges 0 := []

def g4 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (9,7), (10,7), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg3 : Universal (edge g3) 0 :=
  LeafCertificates.relabel g3 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

def g5 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g6 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

def g7 : Edges 11 := [(2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g8 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

def g9 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg8 : Universal (edge g8) 10 :=
  LeafCertificates.relabel g8 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg9 : Universal (edge g9) 6 :=
  LeafCertificates.relabel g9 DeferredCases.g6 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg7 : Universal (edge g7) 13 :=
  combine_pieces g7 g8 g9 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

def g5p1 : Rule (edge g5) :=
  labelled_rule g5 g3 g7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg7) (by decide) (by decide)

def g10 : Edges 3 := [(1,0), (2,0)]

def g11 : Edges 8 := [(1,0), (1,2), (3,2), (4,2), (5,2)]

theorem boundg10 : Universal (edge g10) 4 :=
  LeafCertificates.relabel g10 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg11 : Universal (edge g11) 10 :=
  LeafCertificates.relabel g11 SingleBranchCases.c5558f43bd6e26bd7 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @SingleBranchCases.cf733e81921d71fd7) (by decide)

def g5p6 : Rule (edge g5) :=
  labelled_rule g5 g10 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 20 :=
  by_window ([g5p1, g5p6] : List (Rule (edge g5))).get 20 0 10 (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 7 :=
  LeafCertificates.relabel g6 DeferredCases.g38 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg38) (by decide)

theorem boundg4 : Universal (edge g4) 20 :=
  combine_pieces g4 g5 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 7 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g2p0 : Rule (edge g2) :=
  labelled_rule g2 g3 g4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g12 : Edges 2 := []

def g13 : Edges 11 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (9,7), (10,7)]

theorem boundg12 : Universal (edge g12) 2 :=
  LeafCertificates.relabel g12 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg13 : Universal (edge g13) 13 :=
  LeafCertificates.relabel g13 SingleBranchCases.c640d30b041acf76c ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @SingleBranchCases.c3e41e9613b99454d) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g2) :=
  PortOrder.labelled g2 (PortOrder.four 3 2 11 0) (PortOrder.four 4 2 13 0) (PortOrder.four 4 16 16 0)
    (PortOrder.forests g10 g12 g13 g3) (PortOrder.four_bounds g10 g12 g13 g3 (by exact @boundg10) (by exact @boundg12) (by exact @boundg13) (by exact @boundg3))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g10 g12 g13 g3) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg2at34 : Universal (edge g2) 34 :=
  PortOrder.by_crossing ([g2p0] : List (Rule (edge g2))).get ([a0] : List (PortOrder.Rule (edge g2))).get 34 17 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g2) 34 :=
  LeafCertificates.relabel g2 g2 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg2at34) (by decide)

def g14 : Edges 16 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (9,8), (10,8), (11,8), (12,1), (13,12), (13,14), (13,15)]

theorem case3 : Universal (edge g14) 30 :=
  LeafCertificates.relabel g14 SingleBranchCases.cc6933bec8b3b22f9 ([0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 7, 8, 9, 10]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.cb30345e0144ace82) (by decide)

def g15 : Edges 17 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (9,8), (10,8), (11,8), (12,1), (12,13), (14,12), (14,15), (14,16)]

def targetg15at32grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]).get

def g16 : Edges 1 := []

theorem boundg16 : Universal (edge g16) 1 :=
  LeafCertificates.relabel g16 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

theorem targetg15at32mid : PortOrder.Middle (edge g15) 32 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g15) targetg15at32grade 32 14 18 {14}
    [(12,14,true,0), (15,14,true,0), (1,12,true,0), (0,1,false,0), (2,1,false,0), (7,0,true,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (13,12,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g15) (edge g16) targetg15at32grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg16) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g17 : Edges 16 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (9,7), (10,7), (11,12), (13,11), (13,14), (13,15)]

def g18 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]

def g19 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,7), (8,6), (8,9), (8,10)]

theorem boundg18 : Universal (edge g18) 8 :=
  LeafCertificates.relabel g18 DeferredCases.g20 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @DeferredCases.boundg20) (by decide)

def g20 : Edges 6 := [(0,1), (2,1), (3,2), (4,2), (5,2)]

def g21 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg20 : Universal (edge g20) 8 :=
  LeafCertificates.relabel g20 PilotChildren.g773 ([5, 4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PilotChildren.boundg773) (by decide)

theorem boundg21 : Universal (edge g21) 7 :=
  LeafCertificates.relabel g21 PortPilot.g64 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg19 : Universal (edge g19) 13 :=
  combine_pieces g19 g20 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 7 (by exact @boundg20) (by exact @boundg21) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 18 :=
  combine_pieces g17 g18 g19 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @boundg18) (by exact @boundg19) (by decide) (by decide)

def g15p1 : Rule (edge g15) :=
  labelled_rule g15 g17 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg17) (by exact @boundg3) (by decide) (by decide)

def g22 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (9,7), (10,7), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g23 : Edges 11 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,6), (8,9), (8,10)]

noncomputable def middle0grade : Fin 11 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g23) 19 9 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g23) middle0grade 19 9 9 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,true,0), (6,0,false,0), (8,6,false,0), (9,8,true,0), (10,8,true,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g23) (edge g16) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg16) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g24 : Edges 10 := [(1,0), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g25 : Edges 7 := [(1,0), (2,0), (2,3), (4,2), (4,5), (4,6)]

def g26 : Edges 3 := []

def g27 : Edges 6 := [(1,0), (2,0), (2,3)]

theorem boundg27 : Universal (edge g27) 6 :=
  LeafCertificates.relabel g27 PortBatch.g15 ([2, 5, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg15) (by decide)

def g25p4 : Rule (edge g25) :=
  labelled_rule g25 g3 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg27) (by decide) (by decide)

def g28 : Edges 3 := [(0,1), (0,2)]

def g29 : Edges 3 := [(1,0)]

theorem boundg28 : Universal (edge g28) 4 :=
  LeafCertificates.relabel g28 g10 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg10) (by decide)

theorem boundg29 : Universal (edge g29) 3 :=
  LeafCertificates.relabel g29 DeferredCases.g82 ([0, 2, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg82) (by decide)

def g25p2 : Rule (edge g25) :=
  labelled_rule g25 g28 g29 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg28) (by exact @boundg29) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 10 :=
  by_window ([g25p4, g25p2] : List (Rule (edge g25))).get 10 0 3 (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 3 :=
  LeafCertificates.relabel g26 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

theorem boundg24 : Universal (edge g24) 10 :=
  combine_pieces g24 g25 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @boundg25) (by exact @boundg26) (by decide) (by decide)

def g23p2 : Rule (edge g23) :=
  labelled_rule g23 g24 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg24) (by exact @boundg3) (by decide) (by decide)

def g30 : Edges 10 := [(2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g31 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg31 : Universal (edge g31) 8 :=
  LeafCertificates.relabel g31 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg30 : Universal (edge g30) 12 :=
  combine_pieces g30 g31 g9 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg31) (by exact @boundg9) (by decide) (by decide)

def g23p1 : Rule (edge g23) :=
  labelled_rule g23 g3 g30 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg3) (by exact @boundg30) (by decide) (by decide)

def g32 : Edges 7 := [(1,0), (1,2), (3,2), (4,2), (5,2)]

theorem boundg32 : Universal (edge g32) 10 :=
  LeafCertificates.relabel g32 NearLeaf.g20 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @NearLeaf.boundg20) (by decide)

def g23p6 : Rule (edge g23) :=
  labelled_rule g23 g28 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg28) (by exact @boundg32) (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 19 :=
  ScoreSeed.by_scores ([g23p2, g23p1, g23p6] : List (Rule (edge g23))).get 19 9 9 (by decide) middle0

theorem boundg22 : Universal (edge g22) 19 :=
  combine_pieces g22 g23 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 7 (by exact @boundg23) (by exact @boundg6) (by decide) (by decide)

def g15p0 : Rule (edge g15) :=
  labelled_rule g15 g3 g22 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @boundg3) (by exact @boundg22) (by decide) (by decide)

theorem targetg15at32 : Universal (edge g15) 32 :=
  ScoreSeed.by_scores ([g15p1, g15p0] : List (Rule (edge g15))).get 32 14 18 (by decide) targetg15at32mid

theorem case4 : Universal (edge g15) 32 :=
  LeafCertificates.relabel g15 g15 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg15at32) (by decide)

def g33 : Edges 18 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (9,8), (10,8), (11,8), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g34 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (9,7), (10,7), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g35 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g36 : Edges 11 := [(2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g37 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg37 : Universal (edge g37) 10 :=
  LeafCertificates.relabel g37 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg36 : Universal (edge g36) 13 :=
  combine_pieces g36 g37 g9 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg37) (by exact @boundg9) (by decide) (by decide)

def g35p1 : Rule (edge g35) :=
  labelled_rule g35 g3 g36 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg36) (by decide) (by decide)

def g35p6 : Rule (edge g35) :=
  labelled_rule g35 g28 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg28) (by exact @boundg11) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 20 :=
  by_window ([g35p1, g35p6] : List (Rule (edge g35))).get 20 0 10 (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 20 :=
  combine_pieces g34 g35 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 7 (by exact @boundg35) (by exact @boundg6) (by decide) (by decide)

def g33p0 : Rule (edge g33) :=
  labelled_rule g33 g3 g34 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg3) (by exact @boundg34) (by decide) (by decide)

noncomputable def a1roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g33) :=
  PortOrder.labelled g33 (PortOrder.four 3 2 11 0) (PortOrder.four 4 2 13 0) (PortOrder.four 4 16 16 0)
    (PortOrder.forests g28 g12 g13 g3) (PortOrder.four_bounds g28 g12 g13 g3 (by exact @boundg28) (by exact @boundg12) (by exact @boundg13) (by exact @boundg3))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g33.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g28 g12 g13 g3) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg33at34 : Universal (edge g33) 34 :=
  PortOrder.by_crossing ([g33p0] : List (Rule (edge g33))).get ([a1] : List (PortOrder.Rule (edge g33))).get 34 17 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g33) 34 :=
  LeafCertificates.relabel g33 g33 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg33at34) (by decide)

def g38 : Edges 16 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (9,7), (10,7), (12,11), (13,12), (14,13), (15,13)]

def roottargetg38at30 : Rooting (rev (edge g38)) :=
  ⟨1,([1, 1, 1, 2, 3, 3, 3, 1, 7, 7, 7, 0, 11, 12, 13, 13]).get,([1, 0, 1, 2, 3, 3, 3, 1, 2, 2, 2, 2, 3, 4, 5, 5]).get,rfl,by decide,by decide,by decide⟩

theorem targetg38at30 : Universal (edge g38) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g38) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg38at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case6 : Universal (edge g38) 30 :=
  LeafCertificates.relabel g38 g38 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg38at30) (by decide)

def g39 : Edges 17 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (9,7), (10,7), (12,11), (12,13), (14,12), (15,14), (16,14)]

def roottargetg39at32 : Rooting (rev (edge g39)) :=
  ⟨1,([1, 1, 1, 2, 3, 3, 3, 1, 7, 7, 7, 0, 11, 12, 12, 14, 14]).get,([1, 0, 1, 2, 3, 3, 3, 1, 2, 2, 2, 2, 3, 4, 4, 5, 5]).get,rfl,by decide,by decide,by decide⟩

theorem targetg39at32 : Universal (edge g39) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g39) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg39at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case7 : Universal (edge g39) 32 :=
  LeafCertificates.relabel g39 g39 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg39at32) (by decide)

def g40 : Edges 18 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (9,7), (10,7), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg40at34grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0]).get

theorem targetg40at34mid : PortOrder.Middle (edge g40) 34 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g40) targetg40at34grade 34 15 19 {12}
    [(11,12,true,0), (15,12,false,0), (0,11,false,0), (16,15,false,0), (17,15,false,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (9,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (10,7,false,0), (13,12,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g40) (edge g16) targetg40at34grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @boundg16) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g41 : Edges 17 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g42 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,5), (7,5)]

def g43 : Edges 9 := [(0,1), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5)]

def g44 : Edges 4 := [(0,1)]

theorem boundg44 : Universal (edge g44) 4 :=
  LeafCertificates.relabel g44 DeferredCases.g81 ([3, 1, 0, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg81) (by decide)

def g42p2 : Rule (edge g42) :=
  labelled_rule g42 g10 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg10) (by exact @boundg44) (by decide) (by decide)

def g45 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg45 : Universal (edge g45) 8 :=
  LeafCertificates.relabel g45 NearLeaf.g16 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

def g42p5 : Rule (edge g42) :=
  labelled_rule g42 g12 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg12) (by exact @boundg45) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 12 :=
  by_window ([g42p2, g42p5] : List (Rule (edge g42))).get 12 2 4 (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 11 :=
  LeafCertificates.relabel g43 NearLeaf.g145 ([0, 1, 2, 3, 8, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @NearLeaf.boundg145) (by decide)

theorem boundg41 : Universal (edge g41) 19 :=
  combine_pieces g41 g42 g43 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 11 (by exact @boundg42) (by exact @boundg43) (by decide) (by decide)

def g40p1 : Rule (edge g40) :=
  labelled_rule g40 g41 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg41) (by exact @boundg3) (by decide) (by decide)

def g46 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,6), (9,6), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g47 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,6), (9,6)]

theorem boundg47 : Universal (edge g47) 16 :=
  LeafCertificates.relabel g47 SingleBranchCases.cca5f3e1c1227d7de ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @SingleBranchCases.c7ae9343e394677b5) (by decide)

theorem boundg46 : Universal (edge g46) 20 :=
  combine_pieces g46 g47 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    16 10 (by exact @boundg47) (by exact @boundg8) (by decide) (by decide)

def g40p0 : Rule (edge g40) :=
  labelled_rule g40 g3 g46 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg3) (by exact @boundg46) (by decide) (by decide)

theorem targetg40at34 : Universal (edge g40) 34 :=
  ScoreSeed.by_scores ([g40p1, g40p0] : List (Rule (edge g40))).get 34 15 19 (by decide) targetg40at34mid

theorem case8 : Universal (edge g40) 34 :=
  LeafCertificates.relabel g40 g40 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg40at34) (by decide)

def g48 : Edges 16 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (9,7), (10,7), (12,11), (13,12), (13,14), (13,15)]

def targetg48at30grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem targetg48at30mid : PortOrder.Middle (edge g48) 30 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g48) targetg48at30grade 30 13 16 {13}
    [(12,13,true,0), (14,13,true,0), (11,12,true,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (9,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (10,7,false,0), (15,13,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g48) (edge g16) targetg48at30grade {13} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg16) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g49 : Edges 15 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,6), (9,6), (11,10), (12,11), (12,13), (12,14)]

def g50 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg50 : Universal (edge g50) 7 :=
  LeafCertificates.relabel g50 g21 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg21) (by decide)

theorem boundg49 : Universal (edge g49) 17 :=
  combine_pieces g49 g47 g50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    16 7 (by exact @boundg47) (by exact @boundg50) (by decide) (by decide)

def g48p0 : Rule (edge g48) :=
  labelled_rule g48 g3 g49 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg3) (by exact @boundg49) (by decide) (by decide)

def g51 : Edges 15 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6), (11,10), (12,11), (12,13), (12,14)]

def g52 : Edges 10 := [(0,5), (2,1), (3,1), (4,1), (6,5), (7,6), (7,8), (7,9)]

def g53 : Edges 6 := [(0,1), (2,1), (3,2), (3,4), (3,5)]

theorem boundg53 : Universal (edge g53) 8 :=
  LeafCertificates.relabel g53 PilotChildren.g862 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

theorem boundg52 : Universal (edge g52) 12 :=
  combine_pieces g52 g53 g9 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg53) (by exact @boundg9) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 17 :=
  combine_pieces g51 g18 g52 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg18) (by exact @boundg52) (by decide) (by decide)

def g48p1 : Rule (edge g48) :=
  labelled_rule g48 g51 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg51) (by exact @boundg3) (by decide) (by decide)

theorem targetg48at30 : Universal (edge g48) 30 :=
  ScoreSeed.by_scores ([g48p0, g48p1] : List (Rule (edge g48))).get 30 13 16 (by decide) targetg48at30mid

theorem case9 : Universal (edge g48) 30 :=
  LeafCertificates.relabel g48 g48 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg48at30) (by decide)

def g54 : Edges 17 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (9,7), (10,7), (12,11), (12,13), (14,12), (14,15), (14,16)]

def targetg54at32grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0]).get

theorem targetg54at32mid : PortOrder.Middle (edge g54) 32 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g54) targetg54at32grade 32 14 17 {12}
    [(11,12,true,0), (14,12,false,0), (0,11,false,0), (15,14,true,0), (16,14,true,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (9,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (10,7,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g54) (edge g16) targetg54at32grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg16) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g55 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,6), (9,6), (11,10), (11,12), (13,11), (13,14), (13,15)]

theorem boundg55 : Universal (edge g55) 18 :=
  combine_pieces g55 g47 g31 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 8 (by exact @boundg47) (by exact @boundg31) (by decide) (by decide)

def g54p0 : Rule (edge g54) :=
  labelled_rule g54 g3 g55 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg55) (by decide) (by decide)

def g56 : Edges 16 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6), (11,10), (11,12), (13,11), (13,14), (13,15)]

def g57 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (4,5), (4,6)]

theorem boundg57 : Universal (edge g57) 10 :=
  LeafCertificates.relabel g57 g25 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg25) (by decide)

theorem boundg56 : Universal (edge g56) 18 :=
  combine_pieces g56 g57 g43 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 11 (by exact @boundg57) (by exact @boundg43) (by decide) (by decide)

def g54p1 : Rule (edge g54) :=
  labelled_rule g54 g56 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg56) (by exact @boundg3) (by decide) (by decide)

theorem targetg54at32 : Universal (edge g54) 32 :=
  ScoreSeed.by_scores ([g54p0, g54p1] : List (Rule (edge g54))).get 32 14 17 (by decide) targetg54at32mid

theorem case10 : Universal (edge g54) 32 :=
  LeafCertificates.relabel g54 g54 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg54at32) (by decide)

def g58 : Edges 18 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (9,7), (10,7), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def targetg58at34grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0]).get

theorem targetg58at34mid : PortOrder.Middle (edge g58) 34 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g58) targetg58at34grade 34 15 19 {12}
    [(11,12,true,0), (15,12,false,0), (0,11,false,0), (16,15,true,0), (17,15,true,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (9,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (10,7,false,0), (13,12,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g58) (edge g16) targetg58at34grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @boundg16) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g59 : Edges 17 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6), (11,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g60 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (5,6), (5,7)]

def g60p2 : Rule (edge g60) :=
  labelled_rule g60 g28 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg28) (by exact @boundg44) (by decide) (by decide)

def g61 : Edges 7 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg61 : Universal (edge g61) 8 :=
  LeafCertificates.relabel g61 PendantCases.g889 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg889) (by decide)

def g60p5 : Rule (edge g60) :=
  labelled_rule g60 g3 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg3) (by exact @boundg61) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 12 :=
  by_window ([g60p2, g60p5] : List (Rule (edge g60))).get 12 0 4 (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 19 :=
  combine_pieces g59 g60 g43 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 11 (by exact @boundg60) (by exact @boundg43) (by decide) (by decide)

def g58p1 : Rule (edge g58) :=
  labelled_rule g58 g59 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg59) (by exact @boundg3) (by decide) (by decide)

def g62 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,6), (9,6), (11,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg62 : Universal (edge g62) 20 :=
  combine_pieces g62 g47 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    16 10 (by exact @boundg47) (by exact @boundg37) (by decide) (by decide)

def g58p0 : Rule (edge g58) :=
  labelled_rule g58 g3 g62 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg3) (by exact @boundg62) (by decide) (by decide)

theorem targetg58at34 : Universal (edge g58) 34 :=
  ScoreSeed.by_scores ([g58p1, g58p0] : List (Rule (edge g58))).get 34 15 19 (by decide) targetg58at34mid

theorem case11 : Universal (edge g58) 34 :=
  LeafCertificates.relabel g58 g58 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg58at34) (by decide)

def g63 : Edges 16 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (7,8), (7,9), (7,10), (12,11), (13,12), (14,13), (15,13)]

def g64 : Edges 11 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (9,8), (10,8)]

def g65 : Edges 6 := [(0,1), (2,1), (3,2), (4,3), (5,3)]

theorem boundg65 : Universal (edge g65) 8 :=
  LeafCertificates.relabel g65 SingleBranchCases.c799c2a9c2039b151 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @SingleBranchCases.cb2d8d0798cef3c69) (by decide)

theorem boundg64 : Universal (edge g64) 13 :=
  combine_pieces g64 g18 g65 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg18) (by exact @boundg65) (by decide) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g63) :=
  PortOrder.labelled g63 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g3 g26 g64 g3) (PortOrder.four_bounds g3 g26 g64 g3 (by exact @boundg3) (by exact @boundg26) (by exact @boundg64) (by exact @boundg3))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g63.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g26 g64 g3) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg63at30 : Universal (edge g63) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g63))).get ([a2] : List (PortOrder.Rule (edge g63))).get 30 15 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g63) 30 :=
  LeafCertificates.relabel g63 g63 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg63at30) (by decide)

def g66 : Edges 17 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (7,8), (7,9), (7,10), (12,11), (12,13), (14,12), (15,14), (16,14)]

def g67 : Edges 12 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (9,7), (10,9), (11,9)]

def g68 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (5,4), (6,4)]

theorem boundg68 : Universal (edge g68) 8 :=
  LeafCertificates.relabel g68 SingleBranchCases.c927cb0b667b04fdf ([3, 2, 0, 1, 4, 5, 6]).get false (by decide) (by decide) (by exact @SingleBranchCases.cdff3f0aed8129e77) (by decide)

theorem boundg67 : Universal (edge g67) 13 :=
  combine_pieces g67 g18 g68 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 8 (by exact @boundg18) (by exact @boundg68) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g66) :=
  PortOrder.labelled g66 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g3 g26 g67 g3) (PortOrder.four_bounds g3 g26 g67 g3 (by exact @boundg3) (by exact @boundg26) (by exact @boundg67) (by exact @boundg3))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g66.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g26 g67 g3) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg66at32 : Universal (edge g66) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g66))).get ([a3] : List (PortOrder.Rule (edge g66))).get 32 16 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g66) 32 :=
  LeafCertificates.relabel g66 g66 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg66at32) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow37
