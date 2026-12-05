import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PilotChildren19
import Sumner_PilotChildren24
import Sumner_PortCases02
import Sumner_PortCases04
import Sumner_PortCases05
import Sumner_PortCases07
import Sumner_PortCases10
import Sumner_PortCases15
import Sumner_PortPilotPieces
import Sumner_PureSitesLayer03x03
import Sumner_PureSitesLayer04x03
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow39
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9), (12,1), (13,12), (14,13), (15,13)]

def g1 : Edges 15 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,1), (12,11), (13,12), (14,12)]

def g2 : Edges 0 := []

def g3 : Edges 11 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4), (7,1), (8,7), (9,8), (10,8)]

def g4 : Edges 4 := [(0,1), (0,2), (0,3)]

def g5 : Edges 1 := []

theorem boundg5 : Universal (edge g5) 1 :=
  LeafCertificates.relabel g5 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

noncomputable def middle0grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g3) 17 8 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g3) middle0grade 17 8 8 {1}
    [(0,1,false,0), (7,1,false,0), (3,0,true,0), (8,7,false,0), (4,3,true,0), (9,8,false,0), (5,4,false,0), (6,4,false,0), (10,8,false,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g3) (edge g5) middle0grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g6 : Edges 10 := [(0,1), (0,3), (1,2), (6,1), (7,6), (8,7), (9,7)]

def g7 : Edges 8 := [(0,1), (0,3), (1,2), (4,1), (5,4), (6,5), (7,5)]

def g8 : Edges 2 := []

def g9 : Edges 7 := [(0,1), (3,0), (4,3), (5,4), (6,4)]

theorem boundg2 : Universal (edge g2) 0 :=
  LeafCertificates.relabel g2 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg9 : Universal (edge g9) 7 :=
  LeafCertificates.relabel g9 PureSites.g1377 ([1, 0, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg1377) (by decide)

def g7p0 : Rule (edge g7) :=
  labelled_rule g7 g2 g9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg2) (by exact @boundg9) (by decide) (by decide)

def g10 : Edges 5 := [(0,1), (0,3), (1,2), (4,1)]

theorem boundg8 : Universal (edge g8) 2 :=
  LeafCertificates.relabel g8 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg10 : Universal (edge g10) 5 :=
  LeafCertificates.relabel g10 PortBatch.g314 ([1, 0, 4, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

def g7p5 : Rule (edge g7) :=
  labelled_rule g7 g8 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg8) (by exact @boundg10) (by decide) (by decide)

def g11 : Edges 3 := [(1,0), (2,0)]

def g12 : Edges 4 := [(0,1), (0,3), (1,2)]

theorem boundg11 : Universal (edge g11) 4 :=
  LeafCertificates.relabel g11 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg12 : Universal (edge g12) 4 :=
  LeafCertificates.relabel g12 PortPilot.g29 ([1, 0, 3, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g7p4 : Rule (edge g7) :=
  labelled_rule g7 g11 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg11) (by exact @boundg12) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 9 :=
  by_window ([g7p0, g7p5, g7p4] : List (Rule (edge g7))).get 9 0 4 (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 10 :=
  combine_pieces g6 g7 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 2 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

def g3p4 : Rule (edge g3) :=
  labelled_rule g3 g6 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg6) (by exact @boundg2) (by decide) (by decide)

def g13 : Edges 10 := [(0,1), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,7)]

theorem boundg13 : Universal (edge g13) 11 :=
  LeafCertificates.relabel g13 SingleBranchCases.c2c500ea4e69ad331 ([5, 0, 1, 2, 3, 4, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @SingleBranchCases.c9c840e52672f0688) (by decide)

def g3p0 : Rule (edge g3) :=
  labelled_rule g3 g2 g13 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg2) (by exact @boundg13) (by decide) (by decide)

def g14 : Edges 7 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4)]

theorem boundg14 : Universal (edge g14) 9 :=
  LeafCertificates.relabel g14 SingleBranchCases.cc865e2e7424f72ed ([1, 2, 3, 0, 4, 5, 6]).get true (by decide) (by decide) (by exact @SingleBranchCases.c3ff1286aaa39eb67) (by decide)

def g3p7 : Rule (edge g3) :=
  labelled_rule g3 g11 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg11) (by exact @boundg14) (by decide) (by decide)

def g15 : Edges 7 := [(0,1), (1,2), (3,1), (4,3), (5,4), (6,4)]

def g16 : Edges 3 := [(0,1), (1,2)]

theorem boundg16 : Universal (edge g16) 3 :=
  LeafCertificates.relabel g16 NearLeaf.g28 ([1, 0, 2]).get false (by decide) (by decide) (by exact @NearLeaf.boundg28) (by decide)

def g15p3 : Rule (edge g15) :=
  labelled_rule g15 g11 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg11) (by exact @boundg16) (by decide) (by decide)

def g17 : Edges 4 := [(0,1), (1,2), (3,1)]

theorem boundg17 : Universal (edge g17) 5 :=
  LeafCertificates.relabel g17 NearLeaf.g142 ([1, 0, 3, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

def g15p4 : Rule (edge g15) :=
  labelled_rule g15 g8 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg8) (by exact @boundg17) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 9 :=
  by_window ([g15p3, g15p4] : List (Rule (edge g15))).get 9 2 3 (by decide) (by decide)

def g3p3 : Rule (edge g3) :=
  labelled_rule g3 g15 g11 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 4 (by exact @boundg15) (by exact @boundg11) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 17 :=
  ScoreSeed.by_scores ([g3p4, g3p0, g3p7, g3p3] : List (Rule (edge g3))).get 17 8 8 (by decide) middle0

theorem boundg4 : Universal (edge g4) 6 :=
  LeafCertificates.relabel g4 DeferredCases.g6 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg1 : Universal (edge g1) 17 :=
  combine_pieces g1 g3 g4 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 6 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g0p3 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g18 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (5,6), (7,6), (8,6)]

def g19 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg18 : Universal (edge g18) 11 :=
  LeafCertificates.relabel g18 PureSites.g2075 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PureSites.boundg2075) (by decide)

theorem boundg19 : Universal (edge g19) 5 :=
  LeafCertificates.relabel g19 g17 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @boundg17) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 9 4 1) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,true),(0 : Fin 9)⟩, .inr ⟨(false,true),(1 : Fin 9)⟩, .inr ⟨(false,true),(2 : Fin 9)⟩, .inr ⟨(false,true),(3 : Fin 9)⟩, .inr ⟨(false,true),(4 : Fin 9)⟩, .inr ⟨(false,true),(5 : Fin 9)⟩, .inr ⟨(false,true),(6 : Fin 9)⟩, .inr ⟨(false,true),(7 : Fin 9)⟩, .inr ⟨(false,true),(8 : Fin 9)⟩, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 9 4 1) (PortOrder.four 0 11 5 1) (PortOrder.four 0 11 14 14)
    (PortOrder.forests g2 g18 g19 g5) (PortOrder.four_bounds g2 g18 g19 g5 (by exact @boundg2) (by exact @boundg18) (by exact @boundg19) (by exact @boundg5))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g18 g19 g5) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a1roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 9 4 1) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,true),(0 : Fin 9)⟩, .inr ⟨(false,true),(1 : Fin 9)⟩, .inr ⟨(false,true),(2 : Fin 9)⟩, .inr ⟨(false,true),(3 : Fin 9)⟩, .inr ⟨(false,true),(4 : Fin 9)⟩, .inr ⟨(false,true),(5 : Fin 9)⟩, .inr ⟨(false,true),(6 : Fin 9)⟩, .inr ⟨(false,true),(7 : Fin 9)⟩, .inr ⟨(false,true),(8 : Fin 9)⟩, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 9 4 1) (PortOrder.four 0 11 5 1) (PortOrder.four 0 11 15 10)
    (PortOrder.forests g2 g18 g19 g5) (PortOrder.four_bounds g2 g18 g19 g5 (by exact @boundg2) (by exact @boundg18) (by exact @boundg19) (by exact @boundg5))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g18 g19 g5) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

theorem targetg0at30 : Universal (edge g0) 30 :=
  PortOrder.by_crossing ([g0p3] : List (Rule (edge g0))).get ([a0, a1] : List (PortOrder.Rule (edge g0))).get 30 15 (by decide) (by decide) (by decide)

theorem case0 : Universal (edge g0) 30 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg0at30) (by decide)

def g20 : Edges 17 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g21 : Edges 16 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g22 : Edges 12 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4), (7,1), (7,8), (9,7), (10,9), (11,9)]

def g23 : Edges 11 := [(0,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g24 : Edges 4 := [(0,1), (2,1), (3,1)]

def g25 : Edges 7 := [(0,1), (2,0), (2,3), (4,2), (5,4), (6,4)]

theorem boundg24 : Universal (edge g24) 6 :=
  LeafCertificates.relabel g24 g4 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg4) (by decide)

def g26 : Edges 4 := [(0,1), (2,0), (2,3)]

theorem boundg26 : Universal (edge g26) 4 :=
  LeafCertificates.relabel g26 g12 ([1, 2, 0, 3]).get false (by decide) (by decide) (by exact @boundg12) (by decide)

def g25p4 : Rule (edge g25) :=
  labelled_rule g25 g8 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg8) (by exact @boundg26) (by decide) (by decide)

def g27 : Edges 6 := [(0,1), (2,0), (2,3), (4,2), (5,4)]

theorem boundg27 : Universal (edge g27) 6 :=
  LeafCertificates.relabel g27 PilotChildren.g727 ([0, 4, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PilotChildren.boundg727) (by decide)

def g25p5 : Rule (edge g25) :=
  labelled_rule g25 g2 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg2) (by exact @boundg27) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 8 :=
  by_window ([g25p4, g25p5] : List (Rule (edge g25))).get 8 0 4 (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 12 :=
  combine_pieces g23 g24 g25 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg24) (by exact @boundg25) (by decide) (by decide)

def g22p0 : Rule (edge g22) :=
  labelled_rule g22 g2 g23 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg2) (by exact @boundg23) (by decide) (by decide)

def g28 : Edges 8 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4)]

theorem boundg28 : Universal (edge g28) 9 :=
  LeafCertificates.relabel g28 SingleBranchCases.c37358ff1a3c5152d ([1, 2, 3, 0, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @SingleBranchCases.c746bb6b312ab5ba6) (by decide)

def g22p7 : Rule (edge g22) :=
  labelled_rule g22 g11 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg11) (by exact @boundg28) (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 18 :=
  by_window ([g22p0, g22p7] : List (Rule (edge g22))).get 18 0 9 (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 18 :=
  combine_pieces g21 g22 g4 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @boundg22) (by exact @boundg4) (by decide) (by decide)

def g20p3 : Rule (edge g20) :=
  labelled_rule g20 g21 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg21) (by exact @boundg2) (by decide) (by decide)

def g29 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg29 : Universal (edge g29) 6 :=
  LeafCertificates.relabel g29 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

noncomputable def a2roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 9 5 1) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,true),(0 : Fin 9)⟩, .inr ⟨(false,true),(1 : Fin 9)⟩, .inr ⟨(false,true),(2 : Fin 9)⟩, .inr ⟨(false,true),(3 : Fin 9)⟩, .inr ⟨(false,true),(4 : Fin 9)⟩, .inr ⟨(false,true),(5 : Fin 9)⟩, .inr ⟨(false,true),(6 : Fin 9)⟩, .inr ⟨(false,true),(7 : Fin 9)⟩, .inr ⟨(false,true),(8 : Fin 9)⟩, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g20) :=
  PortOrder.labelled g20 (PortOrder.four 0 9 5 1) (PortOrder.four 0 11 6 1) (PortOrder.four 0 11 15 15)
    (PortOrder.forests g2 g18 g29 g5) (PortOrder.four_bounds g2 g18 g29 g5 (by exact @boundg2) (by exact @boundg18) (by exact @boundg29) (by exact @boundg5))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g20.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g18 g29 g5) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 9 5 1) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,true),(0 : Fin 9)⟩, .inr ⟨(false,true),(1 : Fin 9)⟩, .inr ⟨(false,true),(2 : Fin 9)⟩, .inr ⟨(false,true),(3 : Fin 9)⟩, .inr ⟨(false,true),(4 : Fin 9)⟩, .inr ⟨(false,true),(5 : Fin 9)⟩, .inr ⟨(false,true),(6 : Fin 9)⟩, .inr ⟨(false,true),(7 : Fin 9)⟩, .inr ⟨(false,true),(8 : Fin 9)⟩, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g20) :=
  PortOrder.labelled g20 (PortOrder.four 0 9 5 1) (PortOrder.four 0 11 6 1) (PortOrder.four 0 11 16 10)
    (PortOrder.forests g2 g18 g29 g5) (PortOrder.four_bounds g2 g18 g29 g5 (by exact @boundg2) (by exact @boundg18) (by exact @boundg29) (by exact @boundg5))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g20.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g18 g29 g5) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

theorem targetg20at32 : Universal (edge g20) 32 :=
  PortOrder.by_crossing ([g20p3] : List (Rule (edge g20))).get ([a2, a3] : List (PortOrder.Rule (edge g20))).get 32 16 (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g20) 32 :=
  LeafCertificates.relabel g20 g20 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg20at32) (by decide)

def g30 : Edges 18 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg30at34grade : Fin 18 → ℕ := ([0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg30at34mid : PortOrder.Middle (edge g30) 34 16 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g30) targetg30at34grade 34 16 18 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (8,0,true,0), (2,1,true,0), (12,1,false,0), (9,8,true,0), (13,12,true,0), (15,12,false,0), (10,9,false,0), (11,9,false,0), (16,15,false,0), (17,15,false,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g30) (edge g5) targetg30at34grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g31 : Edges 17 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g32 : Edges 8 := [(0,1), (2,0), (2,3), (2,4), (5,2), (6,5), (7,5)]

theorem boundg32 : Universal (edge g32) 11 :=
  LeafCertificates.relabel g32 SingleBranchCases.c862a82ef2a048983 ([0, 1, 2, 6, 7, 3, 4, 5]).get false (by decide) (by decide) (by exact @SingleBranchCases.c345d902d63b98035) (by decide)

theorem boundg31 : Universal (edge g31) 19 :=
  combine_pieces g31 g32 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 11 (by exact @boundg32) (by exact @boundg18) (by decide) (by decide)

def g30p0 : Rule (edge g30) :=
  labelled_rule g30 g2 g31 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg2) (by exact @boundg31) (by decide) (by decide)

def g33 : Edges 16 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (8,7), (9,7), (10,11), (10,12), (13,10), (14,13), (15,13)]

def g34 : Edges 10 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (8,7), (9,7)]

def g35 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg34 : Universal (edge g34) 18 :=
  LeafCertificates.relabel g34 SingleBranchCases.c58f0c7f8e8ba9d4c ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @SingleBranchCases.c5e299d77bd77c2b5) (by decide)

theorem boundg35 : Universal (edge g35) 8 :=
  LeafCertificates.relabel g35 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg33 : Universal (edge g33) 18 :=
  combine_pieces g33 g34 g35 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 8 (by exact @boundg34) (by exact @boundg35) (by decide) (by decide)

def g30p1 : Rule (edge g30) :=
  labelled_rule g30 g33 g5 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 1 (by exact @boundg33) (by exact @boundg5) (by decide) (by decide)

def g36 : Edges 17 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g37 : Edges 13 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4), (7,1), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g38 : Edges 9 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4)]

theorem boundg38 : Universal (edge g38) 9 :=
  LeafCertificates.relabel g38 SingleBranchCases.c0dfa17f12ad8648a ([1, 2, 3, 6, 0, 7, 8, 4, 5]).get true (by decide) (by decide) (by exact @SingleBranchCases.c6da8471323b51d3a) (by decide)

def g37p7 : Rule (edge g37) :=
  labelled_rule g37 g11 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg11) (by exact @boundg38) (by decide) (by decide)

def g39 : Edges 12 := [(0,1), (2,3), (4,3), (5,3), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg39 : Universal (edge g39) 14 :=
  combine_pieces g39 g32 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg32) (by exact @boundg24) (by decide) (by decide)

def g37p0 : Rule (edge g37) :=
  labelled_rule g37 g2 g39 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg2) (by exact @boundg39) (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 18 :=
  by_window ([g37p7, g37p0] : List (Rule (edge g37))).get 18 0 9 (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 19 :=
  combine_pieces g36 g37 g4 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 6 (by exact @boundg37) (by exact @boundg4) (by decide) (by decide)

def g30p3 : Rule (edge g30) :=
  labelled_rule g30 g36 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg36) (by exact @boundg2) (by decide) (by decide)

theorem targetg30at34 : Universal (edge g30) 34 :=
  ScoreSeed.by_scores ([g30p0, g30p1, g30p3] : List (Rule (edge g30))).get 34 16 18 (by decide) targetg30at34mid

theorem case2 : Universal (edge g30) 34 :=
  LeafCertificates.relabel g30 g30 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg30at34) (by decide)

def g40 : Edges 16 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9), (12,1), (13,12), (13,14), (13,15)]

def targetg40at30grade : Fin 16 → ℕ := ([0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg40at30mid : PortOrder.Middle (edge g40) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g40) targetg40at30grade 30 12 16 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (0,3,false,0), (1,0,true,0), (8,0,true,0), (12,1,false,0), (9,8,true,0), (13,12,false,0), (10,9,false,0), (14,13,true,0), (15,13,true,0), (11,9,false,0), (2,1,true,0), (7,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g40) (edge g5) targetg40at30grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g41 : Edges 15 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,0), (12,11), (12,13), (12,14)]

def g42 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

def g43 : Edges 10 := [(0,1), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (7,9)]

theorem boundg42 : Universal (edge g42) 8 :=
  LeafCertificates.relabel g42 DeferredCases.g20 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg20) (by decide)

def g44 : Edges 6 := [(0,1), (2,0), (3,2), (3,4), (3,5)]

theorem boundg44 : Universal (edge g44) 8 :=
  LeafCertificates.relabel g44 PilotChildren.g906 ([4, 5, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg906) (by decide)

theorem boundg43 : Universal (edge g43) 12 :=
  combine_pieces g43 g44 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg44) (by exact @boundg24) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 17 :=
  combine_pieces g41 g42 g43 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg42) (by exact @boundg43) (by decide) (by decide)

def g40p0 : Rule (edge g40) :=
  labelled_rule g40 g2 g41 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg2) (by exact @boundg41) (by decide) (by decide)

def g45 : Edges 15 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,1), (12,11), (12,13), (12,14)]

def g46 : Edges 11 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4), (7,1), (8,7), (8,9), (8,10)]

def g47 : Edges 10 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4), (7,1)]

def g48 : Edges 8 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4), (7,1)]

def g49 : Edges 7 := [(0,1), (0,3), (1,2), (6,1)]

theorem boundg49 : Universal (edge g49) 7 :=
  LeafCertificates.relabel g49 PortBatch.g421 ([1, 0, 6, 2, 4, 5, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg421) (by decide)

def g48p4 : Rule (edge g48) :=
  labelled_rule g48 g49 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg49) (by exact @boundg2) (by decide) (by decide)

def g48p3 : Rule (edge g48) :=
  labelled_rule g48 g17 g11 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3]).get
    5 4 (by exact @boundg17) (by exact @boundg11) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 11 :=
  by_window ([g48p4, g48p3] : List (Rule (edge g48))).get 11 5 0 (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 11 :=
  combine_pieces g47 g48 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg48) (by exact @boundg8) (by decide) (by decide)

def g46p8 : Rule (edge g46) :=
  labelled_rule g46 g2 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg2) (by exact @boundg47) (by decide) (by decide)

def g50 : Edges 3 := [(0,1), (0,2)]

theorem boundg50 : Universal (edge g50) 4 :=
  LeafCertificates.relabel g50 g11 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg11) (by decide)

def g46p7 : Rule (edge g46) :=
  labelled_rule g46 g50 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg50) (by exact @boundg14) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 18 :=
  by_window ([g46p8, g46p7] : List (Rule (edge g46))).get 18 0 9 (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 18 :=
  combine_pieces g45 g46 g4 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @boundg46) (by exact @boundg4) (by decide) (by decide)

def g40p3 : Rule (edge g40) :=
  labelled_rule g40 g45 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    18 0 (by exact @boundg45) (by exact @boundg2) (by decide) (by decide)

theorem targetg40at30 : Universal (edge g40) 30 :=
  ScoreSeed.by_scores ([g40p0, g40p3] : List (Rule (edge g40))).get 30 12 16 (by decide) targetg40at30mid

theorem case3 : Universal (edge g40) 30 :=
  LeafCertificates.relabel g40 g40 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg40at30) (by decide)

def g51 : Edges 17 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9), (12,1), (12,13), (14,12), (14,15), (14,16)]

def targetg51at32grade : Fin 17 → ℕ := ([0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg51at32mid : PortOrder.Middle (edge g51) 32 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g51) targetg51at32grade 32 14 17 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (8,0,true,0), (12,1,false,0), (9,8,true,0), (14,12,false,0), (10,9,false,0), (11,9,false,0), (15,14,true,0), (16,14,true,0), (13,12,true,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g51) (edge g5) targetg51at32grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g52 : Edges 16 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g53 : Edges 7 := [(0,1), (2,0), (2,3), (4,2), (4,5), (4,6)]

def g54 : Edges 6 := [(0,1), (2,0), (2,3)]

theorem boundg54 : Universal (edge g54) 6 :=
  LeafCertificates.relabel g54 PortBatch.g111 ([2, 5, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg111) (by decide)

def g53p4 : Rule (edge g53) :=
  labelled_rule g53 g2 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg2) (by exact @boundg54) (by decide) (by decide)

def g55 : Edges 3 := [(0,1)]

theorem boundg55 : Universal (edge g55) 3 :=
  LeafCertificates.relabel g55 DeferredCases.g82 ([2, 0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg82) (by decide)

def g53p2 : Rule (edge g53) :=
  labelled_rule g53 g50 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg50) (by exact @boundg55) (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 10 :=
  by_window ([g53p4, g53p2] : List (Rule (edge g53))).get 10 0 3 (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 18 :=
  combine_pieces g52 g53 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 11 (by exact @boundg53) (by exact @boundg18) (by decide) (by decide)

def g51p0 : Rule (edge g51) :=
  labelled_rule g51 g2 g52 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg2) (by exact @boundg52) (by decide) (by decide)

def g56 : Edges 16 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g57 : Edges 12 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4), (7,1), (7,8), (9,7), (9,10), (9,11)]

def g58 : Edges 11 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4), (7,1), (7,8)]

def g59 : Edges 9 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4), (7,1), (7,8)]

def g60 : Edges 7 := [(0,1), (1,2), (3,2), (4,2), (5,6)]

theorem boundg60 : Universal (edge g60) 7 :=
  LeafCertificates.relabel g60 PortPilot.g86 ([4, 0, 1, 2, 3, 6, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg86) (by decide)

def g59p1 : Rule (edge g59) :=
  labelled_rule g59 g60 g5 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg60) (by exact @boundg5) (by decide) (by decide)

def g61 : Edges 5 := [(0,1), (1,2), (3,1), (3,4)]

theorem boundg61 : Universal (edge g61) 5 :=
  LeafCertificates.relabel g61 g10 ([4, 1, 2, 0, 3]).get false (by decide) (by decide) (by exact @boundg10) (by decide)

def g59p3 : Rule (edge g59) :=
  labelled_rule g59 g61 g11 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4]).get
    5 4 (by exact @boundg61) (by exact @boundg11) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 11 :=
  by_window ([g59p1, g59p3] : List (Rule (edge g59))).get 11 5 1 (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 11 :=
  combine_pieces g58 g59 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    11 2 (by exact @boundg59) (by exact @boundg8) (by decide) (by decide)

def g57p9 : Rule (edge g57) :=
  labelled_rule g57 g2 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg2) (by exact @boundg58) (by decide) (by decide)

def g57p7 : Rule (edge g57) :=
  labelled_rule g57 g50 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg50) (by exact @boundg28) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 18 :=
  by_window ([g57p9, g57p7] : List (Rule (edge g57))).get 18 0 9 (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 18 :=
  combine_pieces g56 g57 g4 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @boundg57) (by exact @boundg4) (by decide) (by decide)

def g51p3 : Rule (edge g51) :=
  labelled_rule g51 g56 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg56) (by exact @boundg2) (by decide) (by decide)

theorem targetg51at32 : Universal (edge g51) 32 :=
  ScoreSeed.by_scores ([g51p0, g51p3] : List (Rule (edge g51))).get 32 14 17 (by decide) targetg51at32mid

theorem case4 : Universal (edge g51) 32 :=
  LeafCertificates.relabel g51 g51 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg51at32) (by decide)

def g62 : Edges 18 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def targetg62at34grade : Fin 18 → ℕ := ([0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg62at34mid : PortOrder.Middle (edge g62) 34 16 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g62) targetg62at34grade 34 16 18 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (8,0,true,0), (2,1,true,0), (12,1,false,0), (9,8,true,0), (13,12,true,0), (15,12,false,0), (10,9,false,0), (11,9,false,0), (16,15,true,0), (17,15,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g62) (edge g5) targetg62at34grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g63 : Edges 17 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g64 : Edges 8 := [(0,1), (2,0), (2,3), (2,4), (5,2), (5,6), (5,7)]

theorem boundg64 : Universal (edge g64) 11 :=
  LeafCertificates.relabel g64 SingleBranchCases.c7e84a360dba44b74 ([1, 2, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @SingleBranchCases.c45a1c6783bf2eedd) (by decide)

theorem boundg63 : Universal (edge g63) 19 :=
  combine_pieces g63 g64 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 11 (by exact @boundg64) (by exact @boundg18) (by decide) (by decide)

def g62p0 : Rule (edge g62) :=
  labelled_rule g62 g2 g63 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg2) (by exact @boundg63) (by decide) (by decide)

def g65 : Edges 16 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (8,7), (9,7), (10,11), (10,12), (13,10), (13,14), (13,15)]

def g66 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg66 : Universal (edge g66) 8 :=
  LeafCertificates.relabel g66 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg65 : Universal (edge g65) 18 :=
  combine_pieces g65 g34 g66 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 8 (by exact @boundg34) (by exact @boundg66) (by decide) (by decide)

def g62p1 : Rule (edge g62) :=
  labelled_rule g62 g65 g5 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 1 (by exact @boundg65) (by exact @boundg5) (by decide) (by decide)

def g67 : Edges 17 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g68 : Edges 13 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4), (7,1), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g68p7 : Rule (edge g68) :=
  labelled_rule g68 g50 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg50) (by exact @boundg38) (by decide) (by decide)

def g69 : Edges 12 := [(0,1), (2,3), (4,3), (5,3), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg69 : Universal (edge g69) 14 :=
  combine_pieces g69 g64 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg64) (by exact @boundg24) (by decide) (by decide)

def g68p0 : Rule (edge g68) :=
  labelled_rule g68 g2 g69 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg2) (by exact @boundg69) (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 18 :=
  by_window ([g68p7, g68p0] : List (Rule (edge g68))).get 18 0 9 (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 19 :=
  combine_pieces g67 g68 g4 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 6 (by exact @boundg68) (by exact @boundg4) (by decide) (by decide)

def g62p3 : Rule (edge g62) :=
  labelled_rule g62 g67 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg67) (by exact @boundg2) (by decide) (by decide)

theorem targetg62at34 : Universal (edge g62) 34 :=
  ScoreSeed.by_scores ([g62p0, g62p1, g62p3] : List (Rule (edge g62))).get 34 16 18 (by decide) targetg62at34mid

theorem case5 : Universal (edge g62) 34 :=
  LeafCertificates.relabel g62 g62 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg62at34) (by decide)

def g70 : Edges 16 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8), (12,1), (13,12), (14,13), (15,13)]

def g71 : Edges 11 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,0), (8,7), (9,8), (10,8)]

def g72 : Edges 3 := []

def g73 : Edges 6 := [(0,1), (2,0), (3,2), (4,3), (5,3)]

theorem boundg73 : Universal (edge g73) 7 :=
  LeafCertificates.relabel g73 PortBatch.g584 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

theorem boundg71 : Universal (edge g71) 12 :=
  combine_pieces g71 g42 g73 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 7 (by exact @boundg42) (by exact @boundg73) (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 3 :=
  LeafCertificates.relabel g72 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

noncomputable def a4roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g70) :=
  PortOrder.labelled g70 (PortOrder.four 0 11 3 0) (PortOrder.four 0 12 3 0) (PortOrder.four 0 12 14 0)
    (PortOrder.forests g2 g71 g72 g2) (PortOrder.four_bounds g2 g71 g72 g2 (by exact @boundg2) (by exact @boundg71) (by exact @boundg72) (by exact @boundg2))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g70.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g71 g72 g2) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg70at30 : Universal (edge g70) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g70))).get ([a4] : List (PortOrder.Rule (edge g70))).get 30 15 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g70) 30 :=
  LeafCertificates.relabel g70 g70 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg70at30) (by decide)

def g74 : Edges 17 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g75 : Edges 12 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (9,7), (10,9), (11,9)]

theorem boundg75 : Universal (edge g75) 13 :=
  combine_pieces g75 g42 g25 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 8 (by exact @boundg42) (by exact @boundg25) (by decide) (by decide)

noncomputable def a5roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 3 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g74) :=
  PortOrder.labelled g74 (PortOrder.four 0 12 3 0) (PortOrder.four 0 13 3 0) (PortOrder.four 0 13 15 0)
    (PortOrder.forests g2 g75 g72 g2) (PortOrder.four_bounds g2 g75 g72 g2 (by exact @boundg2) (by exact @boundg75) (by exact @boundg72) (by exact @boundg2))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g74.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g75 g72 g2) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg74at32 : Universal (edge g74) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g74))).get ([a5] : List (PortOrder.Rule (edge g74))).get 32 16 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g74) 32 :=
  LeafCertificates.relabel g74 g74 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg74at32) (by decide)

def g76 : Edges 18 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g77 : Edges 13 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg77 : Universal (edge g77) 16 :=
  combine_pieces g77 g32 g42 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 8 (by exact @boundg32) (by exact @boundg42) (by decide) (by decide)

noncomputable def a6roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 3 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g76) :=
  PortOrder.labelled g76 (PortOrder.four 0 13 3 0) (PortOrder.four 0 16 3 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g2 g77 g72 g2) (PortOrder.four_bounds g2 g77 g72 g2 (by exact @boundg2) (by exact @boundg77) (by exact @boundg72) (by exact @boundg2))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g76.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g77 g72 g2) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg76at34 : Universal (edge g76) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g76))).get ([a6] : List (PortOrder.Rule (edge g76))).get 34 17 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g76) 34 :=
  LeafCertificates.relabel g76 g76 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg76at34) (by decide)

def g78 : Edges 16 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8), (12,1), (13,12), (13,14), (13,15)]

def g79 : Edges 11 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,0), (8,7), (8,9), (8,10)]

theorem boundg79 : Universal (edge g79) 13 :=
  combine_pieces g79 g42 g44 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg42) (by exact @boundg44) (by decide) (by decide)

noncomputable def a7roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g78) :=
  PortOrder.labelled g78 (PortOrder.four 0 11 3 0) (PortOrder.four 0 13 3 0) (PortOrder.four 0 13 14 0)
    (PortOrder.forests g2 g79 g72 g2) (PortOrder.four_bounds g2 g79 g72 g2 (by exact @boundg2) (by exact @boundg79) (by exact @boundg72) (by exact @boundg2))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g78.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g79 g72 g2) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg78at30 : Universal (edge g78) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g78))).get ([a7] : List (PortOrder.Rule (edge g78))).get 30 15 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g78) 30 :=
  LeafCertificates.relabel g78 g78 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg78at30) (by decide)

def g80 : Edges 17 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g81 : Edges 12 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (9,7), (9,10), (9,11)]

theorem boundg81 : Universal (edge g81) 15 :=
  combine_pieces g81 g53 g42 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg53) (by exact @boundg42) (by decide) (by decide)

noncomputable def a8roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 3 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g80) :=
  PortOrder.labelled g80 (PortOrder.four 0 12 3 0) (PortOrder.four 0 15 3 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g2 g81 g72 g2) (PortOrder.four_bounds g2 g81 g72 g2 (by exact @boundg2) (by exact @boundg81) (by exact @boundg72) (by exact @boundg2))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g80.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g81 g72 g2) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg80at32 : Universal (edge g80) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g80))).get ([a8] : List (PortOrder.Rule (edge g80))).get 32 16 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g80) 32 :=
  LeafCertificates.relabel g80 g80 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg80at32) (by decide)

def g82 : Edges 18 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g83 : Edges 13 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

theorem boundg83 : Universal (edge g83) 16 :=
  combine_pieces g83 g64 g42 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 8 (by exact @boundg64) (by exact @boundg42) (by decide) (by decide)

noncomputable def a9roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 3 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g82) :=
  PortOrder.labelled g82 (PortOrder.four 0 13 3 0) (PortOrder.four 0 16 3 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g2 g83 g72 g2) (PortOrder.four_bounds g2 g83 g72 g2 (by exact @boundg2) (by exact @boundg83) (by exact @boundg72) (by exact @boundg2))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g82.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g83 g72 g2) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg82at34 : Universal (edge g82) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g82))).get ([a9] : List (PortOrder.Rule (edge g82))).get 34 17 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g82) 34 :=
  LeafCertificates.relabel g82 g82 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg82at34) (by decide)

def g84 : Edges 16 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (12,1), (13,12), (14,13), (15,13)]

def roottargetg84at30 : Rooting (edge g84) :=
  ⟨14,([1, 12, 1, 0, 3, 4, 4, 4, 0, 8, 8, 8, 13, 14, 14, 13]).get,([4, 3, 4, 5, 6, 7, 7, 7, 5, 6, 6, 6, 2, 1, 0, 2]).get,rfl,by decide,by decide,by decide⟩

theorem targetg84at30 : Universal (edge g84) 30 := by
  intro V _ R ht size
  exact roottargetg84at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case12 : Universal (edge g84) 30 :=
  LeafCertificates.relabel g84 g84 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg84at30) (by decide)

def g85 : Edges 17 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (12,1), (12,13), (14,12), (15,14), (16,14)]

def roottargetg85at32 : Rooting (edge g85) :=
  ⟨15,([1, 12, 1, 0, 3, 4, 4, 4, 0, 8, 8, 8, 14, 12, 15, 15, 14]).get,([4, 3, 4, 5, 6, 7, 7, 7, 5, 6, 6, 6, 2, 3, 1, 0, 2]).get,rfl,by decide,by decide,by decide⟩

theorem targetg85at32 : Universal (edge g85) 32 := by
  intro V _ R ht size
  exact roottargetg85at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case13 : Universal (edge g85) 32 :=
  LeafCertificates.relabel g85 g85 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg85at32) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow39
