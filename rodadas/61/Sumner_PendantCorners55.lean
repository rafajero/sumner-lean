import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCorners55
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,3), (7,3), (8,1), (9,1), (10,0), (10,11), (12,11), (13,11), (14,11), (15,11)]

def g1 : Edges 1 := []

theorem boundg1 : Universal (edge g1) 1 :=
  LeafCertificates.relabel g1 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 16 → ℕ := ([0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g0) 29 14 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g0) middle0grade 29 14 15 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,false,0), (7,3,false,0), (1,2,false,0), (0,1,true,0), (10,0,false,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,11,false,0), (8,1,false,0), (9,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g0) (edge g1) middle0grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g2 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,3), (7,3), (8,1), (9,1), (10,0)]

def g3 : Edges 0 := []

def g4 : Edges 11 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,3), (7,3), (8,1), (9,1), (10,0)]

def g5 : Edges 4 := []

theorem boundg4 : Universal (edge g4) 15 :=
  LeafCertificates.relabel g4 PortBatch.g435 ([1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg435) (by decide)

theorem boundg5 : Universal (edge g5) 4 :=
  LeafCertificates.relabel g5 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg2 : Universal (edge g2) 15 :=
  combine_pieces g2 g4 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    15 4 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 0 :=
  LeafCertificates.relabel g3 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g0p11 : Rule (edge g0) :=
  labelled_rule g0 g2 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inr ()), .inl 11, .inl 12, .inl 13, .inl 14]).get
    15 0 (by exact @boundg2) (by exact @boundg3) (by decide) (by decide)

def g6 : Edges 2 := []

def g7 : Edges 13 := [(2,1), (2,3), (2,4), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,8)]

theorem boundg6 : Universal (edge g6) 2 :=
  LeafCertificates.relabel g6 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

def g8 : Edges 7 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,2)]

def g9 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (5,1)]

def g10 : Edges 6 := [(1,0)]

theorem boundg10 : Universal (edge g10) 6 :=
  LeafCertificates.relabel g10 PortBatch.g508 ([0, 5, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg508) (by decide)

def g8p2 : Rule (edge g8) :=
  labelled_rule g8 g10 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg10) (by exact @boundg3) (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 12 :=
  by_window ([g8p2] : List (Rule (edge g8))).get 12 6 0 (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 9 :=
  LeafCertificates.relabel g9 PortBatch.g379 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg7 : Universal (edge g7) 16 :=
  combine_pieces g7 g8 g9 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 9 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g6 g7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    2 16 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g11 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,3), (7,1), (8,1), (9,0), (9,10), (11,10), (12,10), (13,10), (14,10)]

noncomputable def middle1grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g11) 25 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g11) middle1grade 25 11 13 {10}
    [(9,10,false,0), (11,10,false,0), (12,10,false,0), (13,10,false,0), (14,10,false,0), (0,9,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (7,1,false,0), (8,1,false,0), (6,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g11) (edge g1) middle1grade {10} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g12 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,3), (7,1), (8,1), (9,0)]

def g13 : Edges 10 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,3), (7,1), (8,1), (9,0)]

theorem boundg13 : Universal (edge g13) 13 :=
  LeafCertificates.relabel g13 PortBatch.g438 ([1, 0, 3, 4, 5, 6, 7, 8, 9, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg438) (by decide)

theorem boundg12 : Universal (edge g12) 14 :=
  combine_pieces g12 g13 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3]).get
    13 4 (by exact @boundg13) (by exact @boundg5) (by decide) (by decide)

def g11p10 : Rule (edge g11) :=
  labelled_rule g11 g12 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inr ()), .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg12) (by exact @boundg3) (by decide) (by decide)

def g14 : Edges 12 := [(2,1), (2,3), (2,4), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (11,7)]

def g15 : Edges 5 := [(1,0), (1,2), (1,3), (4,1)]

theorem boundg15 : Universal (edge g15) 7 :=
  LeafCertificates.relabel g15 PortPilot.g3 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

theorem boundg14 : Universal (edge g14) 14 :=
  combine_pieces g14 g8 g15 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 7 (by exact @boundg8) (by exact @boundg15) (by decide) (by decide)

def g11p1 : Rule (edge g11) :=
  labelled_rule g11 g6 g14 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 14 (by exact @boundg6) (by exact @boundg14) (by decide) (by decide)

def g16 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,3), (7,1), (8,1), (10,9), (11,9), (12,9), (13,9)]

def g17 : Edges 9 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,3), (7,1), (8,1)]

def g18 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

theorem boundg17 : Universal (edge g17) 12 :=
  LeafCertificates.relabel g17 PortBatch.g441 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg441) (by decide)

theorem boundg18 : Universal (edge g18) 8 :=
  LeafCertificates.relabel g18 PortBatch.g84 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg16 : Universal (edge g16) 17 :=
  combine_pieces g16 g17 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    12 8 (by exact @boundg17) (by exact @boundg18) (by decide) (by decide)

def g11p9 : Rule (edge g11) :=
  labelled_rule g11 g3 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg3) (by exact @boundg16) (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 25 :=
  ScoreSeed.by_scores ([g11p10, g11p1, g11p9] : List (Rule (edge g11))).get 25 11 13 (by decide) middle1

def g0p6 : Rule (edge g0) :=
  labelled_rule g0 g3 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 25 (by exact @boundg3) (by exact @boundg11) (by decide) (by decide)

theorem fixed55r0t0e0 : Universal (edge g0) 29 :=
  ScoreSeed.by_scores ([g0p11, g0p1, g0p6] : List (Rule (edge g0))).get 29 14 15 (by decide) middle0

theorem corner55r0t0e0 : Universal (PendantPivot.Growth (edge g0) 3 true 0 0) 29 :=
  ForestBudget.transport (E:=edge g0) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get),by decide⟩ (by decide) (by exact @fixed55r0t0e0)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCorners55
