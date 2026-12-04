import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCorners59
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,8), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (8,9), (8,10), (8,11), (8,12), (13,8), (14,8), (15,0)]

def g1 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (10,0)]

def g2 : Edges 4 := []

def g3 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (8,0)]

def g4 : Edges 2 := []

def g5 : Edges 2 := [(1,0)]

def g6 : Edges 6 := []

theorem boundg5 : Universal (edge g5) 2 :=
  LeafCertificates.relabel g5 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

theorem boundg6 : Universal (edge g6) 6 :=
  LeafCertificates.relabel g6 PortBatch.g640 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg640) (by decide)

def g3p1 : Rule (edge g3) :=
  labelled_rule g3 g5 g6 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1]).get
    2 6 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g7 : Edges 1 := []

def g8 : Edges 7 := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6)]

theorem boundg7 : Universal (edge g7) 1 :=
  LeafCertificates.relabel g7 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

def g9 : Edges 0 := []

theorem boundg9 : Universal (edge g9) 0 :=
  LeafCertificates.relabel g9 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g8p0 : Rule (edge g8) :=
  labelled_rule g8 g9 g6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg9) (by exact @boundg6) (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 12 :=
  by_window ([g8p0] : List (Rule (edge g8))).get 12 0 6 (by decide) (by decide)

def g3p0 : Rule (edge g3) :=
  labelled_rule g3 g7 g8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 12 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 14 :=
  by_window ([g3p1, g3p0] : List (Rule (edge g3))).get 14 1 6 (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 2 :=
  LeafCertificates.relabel g4 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg1 : Universal (edge g1) 14 :=
  combine_pieces g1 g3 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8]).get
    14 2 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 4 :=
  LeafCertificates.relabel g2 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

def g0p8 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 8, .inl 9, .inl 10]).get
    14 4 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g10 : Edges 15 := [(0,1), (0,8), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (8,9), (8,10), (8,11), (12,8), (13,8), (14,0)]

def g11 : Edges 3 := []

theorem boundg11 : Universal (edge g11) 3 :=
  LeafCertificates.relabel g11 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g10p8 : Rule (edge g10) :=
  labelled_rule g10 g1 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10]).get
    14 3 (by exact @boundg1) (by exact @boundg11) (by decide) (by decide)

def g12 : Edges 14 := [(0,1), (0,8), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (8,9), (8,10), (11,8), (12,8), (13,0)]

def g13 : Edges 7 := [(0,1), (1,2), (1,3), (4,1), (5,1), (6,0)]

theorem boundg13 : Universal (edge g13) 10 :=
  LeafCertificates.relabel g13 PortBatch.g93 ([0, 1, 4, 5, 2, 3, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg93) (by decide)

def g12p1 : Rule (edge g12) :=
  labelled_rule g12 g13 g6 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg13) (by exact @boundg6) (by decide) (by decide)

def g12p8 : Rule (edge g12) :=
  labelled_rule g12 g1 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10]).get
    14 2 (by exact @boundg1) (by exact @boundg4) (by decide) (by decide)

def g14 : Edges 13 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (1,6), (7,8), (7,9), (10,7), (11,7), (12,0)]

noncomputable def middle0grade : Fin 13 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g14) 19 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g14) middle0grade 19 9 12 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (7,0,true,0), (10,7,false,0), (11,7,false,0), (4,1,true,0), (12,0,false,0), (5,1,true,0), (6,1,true,0), (8,7,true,0), (9,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g14) (edge g7) middle0grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 12 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g15 : Edges 11 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,7), (6,8), (9,6), (10,6)]

def g16 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (0,5)]

def g17 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

def g18 : Edges 5 := []

theorem boundg18 : Universal (edge g18) 5 :=
  linear g18 ([0, 1, 2, 3, 4]).get (by decide) (by decide)

def g16p0 : Rule (edge g16) :=
  labelled_rule g16 g9 g18 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg9) (by exact @boundg18) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 10 :=
  by_window ([g16p0] : List (Rule (edge g16))).get 10 0 5 (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 7 :=
  LeafCertificates.relabel g17 PortBatch.g90 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem boundg15 : Universal (edge g15) 13 :=
  combine_pieces g15 g16 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    10 7 (by exact @boundg16) (by exact @boundg17) (by decide) (by decide)

def g14p0 : Rule (edge g14) :=
  labelled_rule g14 g7 g15 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg7) (by exact @boundg15) (by decide) (by decide)

def g19 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (9,0)]

def g20 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0)]

def g20p1 : Rule (edge g20) :=
  labelled_rule g20 g5 g18 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1]).get
    2 5 (by exact @boundg5) (by exact @boundg18) (by decide) (by decide)

def g20p0 : Rule (edge g20) :=
  labelled_rule g20 g7 g16 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 10 (by exact @boundg7) (by exact @boundg16) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 12 :=
  by_window ([g20p1, g20p0] : List (Rule (edge g20))).get 12 1 5 (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 12 :=
  combine_pieces g19 g20 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    12 2 (by exact @boundg20) (by exact @boundg4) (by decide) (by decide)

def g14p7 : Rule (edge g14) :=
  labelled_rule g14 g19 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inl 9]).get
    12 2 (by exact @boundg19) (by exact @boundg4) (by decide) (by decide)

def g14p1 : Rule (edge g14) :=
  labelled_rule g14 g13 g18 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 5 (by exact @boundg13) (by exact @boundg18) (by decide) (by decide)

def g21 : Edges 12 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (1,6), (7,8), (9,7), (10,7), (11,0)]

def g22 : Edges 6 := [(0,1), (1,2), (3,1), (4,1), (5,0)]

theorem boundg22 : Universal (edge g22) 8 :=
  LeafCertificates.relabel g22 PortPilot.g62 ([0, 1, 4, 2, 3, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg62) (by decide)

def g21p1 : Rule (edge g21) :=
  labelled_rule g21 g22 g18 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @boundg22) (by exact @boundg18) (by decide) (by decide)

def g21p7 : Rule (edge g21) :=
  labelled_rule g21 g19 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inl 7, .inl 8, .inl 9]).get
    12 1 (by exact @boundg19) (by exact @boundg7) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 17 :=
  by_window ([g21p1, g21p7] : List (Rule (edge g21))).get 17 8 1 (by decide) (by decide)

def g14p8 : Rule (edge g14) :=
  labelled_rule g14 g21 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg21) (by exact @boundg9) (by decide) (by decide)

def g23 : Edges 12 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (1,6), (7,8), (7,9), (10,7), (11,0)]

def g24 : Edges 6 := [(0,1), (1,2), (1,3), (4,1), (5,0)]

theorem boundg24 : Universal (edge g24) 7 :=
  LeafCertificates.relabel g24 PortBatch.g116 ([0, 1, 3, 4, 2, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

def g23p1 : Rule (edge g23) :=
  labelled_rule g23 g24 g18 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 5 (by exact @boundg24) (by exact @boundg18) (by decide) (by decide)

def g25 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (8,0)]

theorem boundg25 : Universal (edge g25) 12 :=
  combine_pieces g25 g20 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7]).get
    12 1 (by exact @boundg20) (by exact @boundg7) (by decide) (by decide)

def g23p7 : Rule (edge g23) :=
  labelled_rule g23 g25 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8]).get
    12 2 (by exact @boundg25) (by exact @boundg4) (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 17 :=
  by_window ([g23p1, g23p7] : List (Rule (edge g23))).get 17 7 2 (by decide) (by decide)

def g14p10 : Rule (edge g14) :=
  labelled_rule g14 g9 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg9) (by exact @boundg23) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 19 :=
  ScoreSeed.by_scores ([g14p0, g14p7, g14p1, g14p8, g14p10] : List (Rule (edge g14))).get 19 9 12 (by decide) middle0

def g12p2 : Rule (edge g12) :=
  labelled_rule g12 g14 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg14) (by exact @boundg9) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 21 :=
  by_window ([g12p1, g12p8, g12p2] : List (Rule (edge g12))).get 21 10 0 (by decide) (by decide)

def g10p9 : Rule (edge g10) :=
  labelled_rule g10 g12 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg12) (by exact @boundg9) (by decide) (by decide)

def g26 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (5,1), (6,1), (7,0)]

noncomputable def middle1grade : Fin 8 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g26) 12 2 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g26) middle1grade 12 2 8 {1}
    [(0,1,false,0), (5,1,false,0), (6,1,false,0), (7,0,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g26) (edge g7) middle1grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 8 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g27 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (5,1), (6,0)]

theorem boundg27 : Universal (edge g27) 9 :=
  LeafCertificates.relabel g27 PortBatch.g114 ([0, 1, 3, 4, 5, 2, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

def g26p5 : Rule (edge g26) :=
  labelled_rule g26 g9 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg9) (by exact @boundg27) (by decide) (by decide)

def g26p2 : Rule (edge g26) :=
  labelled_rule g26 g13 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 0 (by exact @boundg13) (by exact @boundg9) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 12 :=
  ScoreSeed.by_scores ([g26p5, g26p2] : List (Rule (edge g26))).get 12 2 8 (by decide) middle1

def g10p1 : Rule (edge g10) :=
  labelled_rule g10 g26 g6 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 6 (by exact @boundg26) (by exact @boundg6) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 24 :=
  by_window ([g10p8, g10p9, g10p1] : List (Rule (edge g10))).get 24 12 0 (by decide) (by decide)

def g0p9 : Rule (edge g0) :=
  labelled_rule g0 g10 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg10) (by exact @boundg9) (by decide) (by decide)

theorem fixed59r0t0e0 : Universal (edge g0) 29 :=
  by_window ([g0p8, g0p9] : List (Rule (edge g0))).get 29 14 0 (by decide) (by decide)

theorem corner59r0t0e0 : Universal (PendantPivot.Growth (edge g0) 0 true 0 0) 29 :=
  ForestBudget.transport (E:=edge g0) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get),by decide⟩ (by decide) (by exact @fixed59r0t0e0)

def g28 : Edges 17 := [(0,1), (0,8), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (8,9), (8,10), (8,11), (8,12), (13,8), (14,8), (15,0), (16,0)]

def g29 : Edges 12 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (10,0), (11,0)]

def g30 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (8,0), (9,0)]

def g31 : Edges 3 := [(1,0), (2,0)]

theorem boundg31 : Universal (edge g31) 4 :=
  LeafCertificates.relabel g31 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

def g30p1 : Rule (edge g30) :=
  labelled_rule g30 g31 g6 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2]).get
    4 6 (by exact @boundg31) (by exact @boundg6) (by decide) (by decide)

def g30p0 : Rule (edge g30) :=
  labelled_rule g30 g4 g8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 12 (by exact @boundg4) (by exact @boundg8) (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 16 :=
  by_window ([g30p1, g30p0] : List (Rule (edge g30))).get 16 2 6 (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 16 :=
  combine_pieces g29 g30 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9]).get
    16 2 (by exact @boundg30) (by exact @boundg4) (by decide) (by decide)

def g28p8 : Rule (edge g28) :=
  labelled_rule g28 g29 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @boundg29) (by exact @boundg2) (by decide) (by decide)

def g32 : Edges 16 := [(0,1), (0,8), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (8,9), (8,10), (8,11), (12,8), (13,8), (14,0), (15,0)]

def g33 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,1), (6,1), (7,0), (8,0)]

noncomputable def middle2grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g33) 13 2 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g33) middle2grade 13 2 8 {1}
    [(0,1,false,0), (5,1,false,0), (6,1,false,0), (7,0,false,0), (8,0,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g33) (edge g7) middle2grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 8 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g34 : Edges 6 := [(0,1), (0,2), (0,3), (4,0), (5,0)]

theorem boundg34 : Universal (edge g34) 9 :=
  LeafCertificates.relabel g34 PortBatch.g379 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

def g33p0 : Rule (edge g33) :=
  labelled_rule g33 g4 g34 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 9 (by exact @boundg4) (by exact @boundg34) (by decide) (by decide)

def g35 : Edges 8 := [(0,1), (1,2), (1,3), (4,1), (5,1), (6,0), (7,0)]

def g36 : Edges 5 := [(3,0), (4,0)]

theorem boundg36 : Universal (edge g36) 5 :=
  combine_pieces g36 g31 g4 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2]).get
    4 2 (by exact @boundg31) (by exact @boundg4) (by decide) (by decide)

def g35p1 : Rule (edge g35) :=
  labelled_rule g35 g36 g4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg36) (by exact @boundg4) (by decide) (by decide)

def g37 : Edges 7 := [(0,1), (1,2), (3,1), (4,1), (5,0), (6,0)]

noncomputable def middle3grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g37) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g37) middle3grade 9 4 4 {1}
    [(0,1,false,0), (3,1,false,0), (4,1,false,0), (5,0,false,0), (6,0,false,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g37) (edge g7) middle3grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g37p1 : Rule (edge g37) :=
  labelled_rule g37 g36 g7 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg36) (by exact @boundg7) (by decide) (by decide)

def g38 : Edges 4 := [(0,1), (2,0), (3,0)]

theorem boundg38 : Universal (edge g38) 5 :=
  LeafCertificates.relabel g38 PortPilot.g16 ([0, 3, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

def g37p0 : Rule (edge g37) :=
  labelled_rule g37 g4 g38 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 5 (by exact @boundg4) (by exact @boundg38) (by decide) (by decide)

def g39 : Edges 6 := [(0,1), (1,2), (3,1), (4,0), (5,0)]

theorem boundg39 : Universal (edge g39) 7 :=
  LeafCertificates.relabel g39 PortBatch.g333 ([0, 1, 3, 2, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg333) (by decide)

def g37p3 : Rule (edge g37) :=
  labelled_rule g37 g9 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg9) (by exact @boundg39) (by decide) (by decide)

def g40 : Edges 6 := [(0,1), (2,1), (3,1), (4,0), (5,0)]

theorem boundg40 : Universal (edge g40) 8 :=
  LeafCertificates.relabel g40 PortBatch.g810 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

def g37p2 : Rule (edge g37) :=
  labelled_rule g37 g40 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg40) (by exact @boundg9) (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 9 :=
  ScoreSeed.by_scores ([g37p1, g37p0, g37p3, g37p2] : List (Rule (edge g37))).get 9 4 4 (by decide) middle3

def g35p2 : Rule (edge g35) :=
  labelled_rule g35 g37 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg37) (by exact @boundg9) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 11 :=
  by_window ([g35p1, g35p2] : List (Rule (edge g35))).get 11 5 0 (by decide) (by decide)

def g33p2 : Rule (edge g33) :=
  labelled_rule g33 g35 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @boundg35) (by exact @boundg9) (by decide) (by decide)

def g41 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (5,1), (6,0), (7,0)]

def g42 : Edges 4 := [(2,0), (3,0)]

theorem boundg42 : Universal (edge g42) 4 :=
  LeafCertificates.relabel g42 PortBatch.g550 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

def g41p1 : Rule (edge g41) :=
  labelled_rule g41 g42 g11 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg42) (by exact @boundg11) (by decide) (by decide)

def g43 : Edges 5 := [(0,1), (0,2), (0,3), (4,0)]

theorem boundg43 : Universal (edge g43) 7 :=
  LeafCertificates.relabel g43 PortPilot.g3 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

def g41p0 : Rule (edge g41) :=
  labelled_rule g41 g4 g43 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 7 (by exact @boundg4) (by exact @boundg43) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 11 :=
  by_window ([g41p1, g41p0] : List (Rule (edge g41))).get 11 2 3 (by decide) (by decide)

def g33p5 : Rule (edge g33) :=
  labelled_rule g33 g9 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg9) (by exact @boundg41) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 13 :=
  ScoreSeed.by_scores ([g33p0, g33p2, g33p5] : List (Rule (edge g33))).get 13 2 8 (by decide) middle2

def g32p1 : Rule (edge g32) :=
  labelled_rule g32 g33 g6 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @boundg33) (by exact @boundg6) (by decide) (by decide)

def g32p8 : Rule (edge g32) :=
  labelled_rule g32 g29 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 3 (by exact @boundg29) (by exact @boundg11) (by decide) (by decide)

def g44 : Edges 15 := [(0,1), (0,8), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (8,9), (8,10), (11,8), (12,8), (13,0), (14,0)]

def g44p1 : Rule (edge g44) :=
  labelled_rule g44 g35 g6 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg35) (by exact @boundg6) (by decide) (by decide)

def g44p8 : Rule (edge g44) :=
  labelled_rule g44 g29 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 2 (by exact @boundg29) (by exact @boundg4) (by decide) (by decide)

def g45 : Edges 14 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (1,6), (7,8), (7,9), (10,7), (11,7), (12,0), (13,0)]

noncomputable def middle4grade : Fin 14 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g45) 21 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g45) middle4grade 21 10 12 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,1,true,0), (7,0,true,0), (10,7,false,0), (11,7,false,0), (12,0,false,0), (13,0,false,0), (6,1,true,0), (8,7,true,0), (9,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g45) (edge g7) middle4grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g45p0 : Rule (edge g45) :=
  labelled_rule g45 g4 g15 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg4) (by exact @boundg15) (by decide) (by decide)

def g45p1 : Rule (edge g45) :=
  labelled_rule g45 g35 g18 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 5 (by exact @boundg35) (by exact @boundg18) (by decide) (by decide)

def g46 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (9,0), (10,0)]

def g47 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (8,0)]

def g47p1 : Rule (edge g47) :=
  labelled_rule g47 g31 g18 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2]).get
    4 5 (by exact @boundg31) (by exact @boundg18) (by decide) (by decide)

def g47p0 : Rule (edge g47) :=
  labelled_rule g47 g4 g16 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 10 (by exact @boundg4) (by exact @boundg16) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 14 :=
  by_window ([g47p1, g47p0] : List (Rule (edge g47))).get 14 2 5 (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 14 :=
  combine_pieces g46 g47 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8]).get
    14 2 (by exact @boundg47) (by exact @boundg4) (by decide) (by decide)

def g45p7 : Rule (edge g45) :=
  labelled_rule g45 g46 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 2 (by exact @boundg46) (by exact @boundg4) (by decide) (by decide)

def g48 : Edges 13 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (1,6), (7,8), (9,7), (10,7), (11,0), (12,0)]

def g48p1 : Rule (edge g48) :=
  labelled_rule g48 g37 g18 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 5 (by exact @boundg37) (by exact @boundg18) (by decide) (by decide)

def g48p7 : Rule (edge g48) :=
  labelled_rule g48 g46 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 1 (by exact @boundg46) (by exact @boundg7) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 19 :=
  by_window ([g48p1, g48p7] : List (Rule (edge g48))).get 19 9 1 (by decide) (by decide)

def g45p8 : Rule (edge g45) :=
  labelled_rule g45 g48 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg48) (by exact @boundg9) (by decide) (by decide)

def g49 : Edges 13 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (1,6), (7,8), (7,9), (10,7), (11,0), (12,0)]

def g50 : Edges 7 := [(0,1), (1,2), (1,3), (4,1), (5,0), (6,0)]

def g50p1 : Rule (edge g50) :=
  labelled_rule g50 g42 g4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg42) (by exact @boundg4) (by decide) (by decide)

def g51 : Edges 4 := [(0,1), (0,2), (3,0)]

theorem boundg51 : Universal (edge g51) 5 :=
  LeafCertificates.relabel g51 g38 ([0, 2, 3, 1]).get true (by decide) (by decide) (by exact @boundg38) (by decide)

def g50p0 : Rule (edge g50) :=
  labelled_rule g50 g4 g51 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 5 (by exact @boundg4) (by exact @boundg51) (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 9 :=
  by_window ([g50p1, g50p0] : List (Rule (edge g50))).get 9 2 2 (by decide) (by decide)

def g49p1 : Rule (edge g49) :=
  labelled_rule g49 g50 g18 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 5 (by exact @boundg50) (by exact @boundg18) (by decide) (by decide)

def g52 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (8,0), (9,0)]

theorem boundg52 : Universal (edge g52) 14 :=
  combine_pieces g52 g47 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7, .inl 8]).get
    14 1 (by exact @boundg47) (by exact @boundg7) (by decide) (by decide)

def g49p7 : Rule (edge g49) :=
  labelled_rule g49 g52 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg52) (by exact @boundg4) (by decide) (by decide)

def g53 : Edges 12 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (1,6), (7,8), (9,7), (10,0), (11,0)]

def g54 : Edges 9 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,7), (8,6)]

def g55 : Edges 3 := [(0,1), (2,0)]

theorem boundg55 : Universal (edge g55) 3 :=
  LeafCertificates.relabel g55 PortPilot.g22 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

theorem boundg54 : Universal (edge g54) 10 :=
  combine_pieces g54 g16 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @boundg16) (by exact @boundg55) (by decide) (by decide)

def g53p0 : Rule (edge g53) :=
  labelled_rule g53 g4 g54 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 10 (by exact @boundg4) (by exact @boundg54) (by decide) (by decide)

def g53p1 : Rule (edge g53) :=
  labelled_rule g53 g39 g18 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 5 (by exact @boundg39) (by exact @boundg18) (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 17 :=
  by_window ([g53p0, g53p1] : List (Rule (edge g53))).get 17 2 5 (by decide) (by decide)

def g49p8 : Rule (edge g49) :=
  labelled_rule g49 g53 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg53) (by exact @boundg9) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 19 :=
  by_window ([g49p1, g49p7, g49p8] : List (Rule (edge g49))).get 19 9 0 (by decide) (by decide)

def g45p10 : Rule (edge g45) :=
  labelled_rule g45 g9 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg9) (by exact @boundg49) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 21 :=
  ScoreSeed.by_scores ([g45p0, g45p1, g45p7, g45p8, g45p10] : List (Rule (edge g45))).get 21 10 12 (by decide) middle4

def g44p2 : Rule (edge g44) :=
  labelled_rule g44 g45 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg45) (by exact @boundg9) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 23 :=
  by_window ([g44p1, g44p8, g44p2] : List (Rule (edge g44))).get 23 11 0 (by decide) (by decide)

def g32p9 : Rule (edge g32) :=
  labelled_rule g32 g44 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg44) (by exact @boundg9) (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 26 :=
  by_window ([g32p1, g32p8, g32p9] : List (Rule (edge g32))).get 26 13 0 (by decide) (by decide)

def g28p9 : Rule (edge g28) :=
  labelled_rule g28 g32 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 0 (by exact @boundg32) (by exact @boundg9) (by decide) (by decide)

def g56 : Edges 16 := [(0,1), (0,8), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (8,9), (8,10), (8,11), (8,12), (13,8), (14,0), (15,0)]

def g57 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,1), (7,0), (8,0)]

def g57p1 : Rule (edge g57) :=
  labelled_rule g57 g42 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @boundg42) (by exact @boundg2) (by decide) (by decide)

def g58 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (5,0)]

theorem boundg58 : Universal (edge g58) 9 :=
  LeafCertificates.relabel g58 PortBatch.g290 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

def g57p0 : Rule (edge g57) :=
  labelled_rule g57 g4 g58 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 9 (by exact @boundg4) (by exact @boundg58) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 13 :=
  by_window ([g57p1, g57p0] : List (Rule (edge g57))).get 13 2 4 (by decide) (by decide)

def g56p1 : Rule (edge g56) :=
  labelled_rule g56 g57 g6 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @boundg57) (by exact @boundg6) (by decide) (by decide)

def g59 : Edges 15 := [(0,1), (0,8), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (8,9), (8,10), (8,11), (12,8), (13,0), (14,0)]

def g59p1 : Rule (edge g59) :=
  labelled_rule g59 g41 g6 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg41) (by exact @boundg6) (by decide) (by decide)

def g60 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (9,0), (10,0)]

theorem boundg60 : Universal (edge g60) 16 :=
  combine_pieces g60 g30 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8, .inl 9]).get
    16 1 (by exact @boundg30) (by exact @boundg7) (by decide) (by decide)

def g59p8 : Rule (edge g59) :=
  labelled_rule g59 g60 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @boundg60) (by exact @boundg11) (by decide) (by decide)

def g61 : Edges 14 := [(0,1), (0,8), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (8,9), (8,10), (11,8), (12,0), (13,0)]

def g62 : Edges 11 := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (7,8), (7,9), (10,7)]

theorem boundg62 : Universal (edge g62) 12 :=
  combine_pieces g62 g8 g51 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 5 (by exact @boundg8) (by exact @boundg51) (by decide) (by decide)

def g61p0 : Rule (edge g61) :=
  labelled_rule g61 g4 g62 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 12 (by exact @boundg4) (by exact @boundg62) (by decide) (by decide)

def g61p1 : Rule (edge g61) :=
  labelled_rule g61 g50 g6 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 6 (by exact @boundg50) (by exact @boundg6) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 21 :=
  by_window ([g61p0, g61p1] : List (Rule (edge g61))).get 21 2 6 (by decide) (by decide)

def g59p9 : Rule (edge g59) :=
  labelled_rule g59 g61 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg61) (by exact @boundg9) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 24 :=
  by_window ([g59p1, g59p8, g59p9] : List (Rule (edge g59))).get 24 11 0 (by decide) (by decide)

def g56p9 : Rule (edge g56) :=
  labelled_rule g56 g59 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg59) (by exact @boundg9) (by decide) (by decide)

def g56p8 : Rule (edge g56) :=
  labelled_rule g56 g60 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @boundg60) (by exact @boundg2) (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 28 :=
  by_window ([g56p1, g56p9, g56p8] : List (Rule (edge g56))).get 28 13 0 (by decide) (by decide)

def g28p13 : Rule (edge g28) :=
  labelled_rule g28 g9 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 28 (by exact @boundg9) (by exact @boundg56) (by decide) (by decide)

def g63 : Edges 7 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,0)]

def g63p0 : Rule (edge g63) :=
  labelled_rule g63 g4 g2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg4) (by exact @boundg2) (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 11 :=
  by_window ([g63p0] : List (Rule (edge g63))).get 11 2 4 (by decide) (by decide)

noncomputable def a0roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 7 0 6) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,true),(0 : Fin 6)⟩, .inr ⟨(true,true),(1 : Fin 6)⟩, .inr ⟨(true,true),(2 : Fin 6)⟩, .inr ⟨(true,true),(3 : Fin 6)⟩, .inr ⟨(true,true),(4 : Fin 6)⟩, .inr ⟨(true,true),(5 : Fin 6)⟩, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g28) :=
  PortOrder.labelled g28 (PortOrder.four 2 7 0 6) (PortOrder.four 2 11 0 6) (PortOrder.four 2 13 0 15)
    (PortOrder.forests g4 g63 g9 g6) (PortOrder.four_bounds g4 g63 g9 g6 (by exact @boundg4) (by exact @boundg63) (by exact @boundg9) (by exact @boundg6))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g28.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g63 g9 g6) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed59r1t0e0 : Universal (edge g28) 31 :=
  PortOrder.by_crossing ([g28p8, g28p9, g28p13] : List (Rule (edge g28))).get ([a0] : List (PortOrder.Rule (edge g28))).get 31 15 (by decide) (by decide) (by decide)

theorem corner59r1t0e0 : Universal (PendantPivot.Growth (edge g0) 0 true 1 0) 31 :=
  ForestBudget.transport (E:=edge g28) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get),by decide⟩ (by decide) (by exact @fixed59r1t0e0)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCorners59
