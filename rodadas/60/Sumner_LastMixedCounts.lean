import Sumner_LeafGap
import Sumner_CatalogMixed

namespace SumnerLocal.ThreeArmBounds.Pivot.AllSeventy
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 17 := [(0,1), (0,8), (0,16), (1,7), (2,1), (2,3), (4,2), (5,2), (6,2), (8,14), (9,8), (9,10), (11,9), (12,9), (13,9), (15,0)]

def g1 : Edges 1 := []

def g2 : Edges 15 := [(0,6), (1,0), (1,2), (3,1), (4,1), (5,1), (7,13), (8,7), (8,9), (10,8), (11,8), (12,8)]

theorem boundg1 : Universal (edge g1) 1 :=
  LeafCertificates.relabel g1 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

def g3 : Edges 7 := [(0,6), (1,0), (1,2), (3,1), (4,1), (5,1)]

def g4 : Edges 8 := [(0,6), (1,0), (1,2), (3,1), (4,1), (5,1)]

theorem boundg3 : Universal (edge g3) 9 :=
  LeafCertificates.relabel g3 PortBatch.g114 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

theorem boundg4 : Universal (edge g4) 9 :=
  LeafCertificates.relabel g4 PortBatch.g232 ([1, 2, 3, 4, 5, 6, 7, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg232) (by decide)

theorem boundg2 : Universal (edge g2) 16 :=
  combine_pieces g2 g3 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    9 9 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14)]).get
    1 16 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g5 : Edges 0 := []

def g6 : Edges 16 := [(0,1), (0,7), (0,15), (1,6), (2,1), (2,3), (4,2), (5,2), (7,13), (8,7), (8,9), (10,8), (11,8), (12,8), (14,0)]

theorem boundg5 : Universal (edge g5) 0 :=
  LeafCertificates.relabel g5 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

noncomputable def middle0grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g6) 25 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g6) middle0grade 25 10 13 {8}
    [(7,8,true,0), (10,8,false,0), (11,8,false,0), (12,8,false,0), (0,7,false,0), (13,7,true,0), (1,0,true,0), (15,0,true,0), (2,1,false,0), (3,2,true,0), (6,1,true,0), (4,2,false,0), (5,2,false,0), (14,0,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g6) (edge g1) middle0grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g7 : Edges 14 := [(0,5), (1,0), (1,2), (3,1), (4,1), (6,12), (7,6), (7,8), (9,7), (10,7), (11,7)]

def g8 : Edges 7 := [(0,5), (1,0), (1,2), (3,1), (4,1)]

theorem boundg8 : Universal (edge g8) 7 :=
  LeafCertificates.relabel g8 PortBatch.g470 ([1, 0, 3, 5, 6, 2, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg470) (by decide)

theorem boundg7 : Universal (edge g7) 14 :=
  combine_pieces g7 g3 g8 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 6]).get
    9 7 (by exact @boundg3) (by exact @boundg8) (by decide) (by decide)

def g6p0 : Rule (edge g6) :=
  labelled_rule g6 g1 g7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
    1 14 (by exact @boundg1) (by exact @boundg7) (by decide) (by decide)

def g9 : Edges 14 := [(0,5), (0,13), (1,2), (3,1), (4,1), (5,11), (6,5), (6,7), (8,6), (9,6), (10,6), (12,0)]

def g10 : Edges 10 := [(0,1), (0,9), (1,7), (2,1), (2,3), (4,2), (5,2), (6,2), (8,0)]

def g11 : Edges 4 := [(0,1), (2,0), (3,0)]

theorem boundg10 : Universal (edge g10) 13 :=
  LeafCertificates.relabel g10 PortBatch.g230 ([0, 2, 3, 4, 5, 6, 7, 8, 9, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg230) (by decide)

theorem boundg11 : Universal (edge g11) 5 :=
  LeafCertificates.relabel g11 PortPilot.g16 ([0, 3, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

theorem boundg9 : Universal (edge g9) 15 :=
  combine_pieces g9 g10 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 5 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

def g6p1 : Rule (edge g6) :=
  labelled_rule g6 g9 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 1 (by exact @boundg9) (by exact @boundg1) (by decide) (by decide)

def g12 : Edges 15 := [(0,1), (0,6), (0,14), (1,5), (2,1), (3,2), (4,2), (6,12), (7,6), (7,8), (9,7), (10,7), (11,7), (13,0)]

noncomputable def middle1grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g12) 24 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g12) middle1grade 24 10 12 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,false,0), (10,7,false,0), (0,6,false,0), (12,6,true,0), (1,0,true,0), (14,0,true,0), (5,1,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (11,7,false,0), (13,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g12) (edge g1) middle1grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g13 : Edges 13 := [(0,4), (1,0), (2,1), (3,1), (5,11), (6,5), (6,7), (8,6), (9,6), (10,6)]

def g14 : Edges 6 := [(0,4), (1,0), (2,1), (3,1)]

theorem boundg14 : Universal (edge g14) 6 :=
  LeafCertificates.relabel g14 PortBatch.g306 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

theorem boundg13 : Universal (edge g13) 13 :=
  combine_pieces g13 g3 g14 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5]).get
    9 6 (by exact @boundg3) (by exact @boundg14) (by decide) (by decide)

def g12p0 : Rule (edge g12) :=
  labelled_rule g12 g1 g13 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12)]).get
    1 13 (by exact @boundg1) (by exact @boundg13) (by decide) (by decide)

def g15 : Edges 13 := [(0,4), (0,12), (2,1), (3,1), (4,10), (5,4), (5,6), (7,5), (8,5), (9,5), (11,0)]

def g16 : Edges 3 := [(1,0), (2,0)]

theorem boundg16 : Universal (edge g16) 4 :=
  LeafCertificates.relabel g16 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg15 : Universal (edge g15) 14 :=
  combine_pieces g15 g10 g16 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 4 (by exact @boundg10) (by exact @boundg16) (by decide) (by decide)

def g12p1 : Rule (edge g12) :=
  labelled_rule g12 g15 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 1 (by exact @boundg15) (by exact @boundg1) (by decide) (by decide)

def g17 : Edges 14 := [(0,1), (0,5), (0,13), (1,4), (2,1), (3,2), (5,11), (6,5), (6,7), (8,6), (9,6), (10,6), (12,0)]

noncomputable def middle2grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g17) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g17) middle2grade 22 9 11 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,false,0), (9,6,false,0), (0,5,false,0), (11,5,true,0), (1,0,true,0), (13,0,true,0), (4,1,true,0), (2,1,false,0), (3,2,false,0), (10,6,false,0), (12,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g17) (edge g1) middle2grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g18 : Edges 12 := [(0,3), (1,0), (2,1), (4,10), (5,4), (5,6), (7,5), (8,5), (9,5)]

def g19 : Edges 5 := [(0,3), (1,0), (2,1)]

theorem boundg19 : Universal (edge g19) 5 :=
  LeafCertificates.relabel g19 PortPilot.g32 ([1, 0, 4, 3, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg32) (by decide)

theorem boundg18 : Universal (edge g18) 12 :=
  combine_pieces g18 g3 g19 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    9 5 (by exact @boundg3) (by exact @boundg19) (by decide) (by decide)

def g17p0 : Rule (edge g17) :=
  labelled_rule g17 g1 g18 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg1) (by exact @boundg18) (by decide) (by decide)

def g20 : Edges 12 := [(0,3), (0,11), (2,1), (3,9), (4,3), (4,5), (6,4), (7,4), (8,4), (10,0)]

def g21 : Edges 2 := [(1,0)]

theorem boundg21 : Universal (edge g21) 2 :=
  LeafCertificates.relabel g21 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

theorem boundg20 : Universal (edge g20) 13 :=
  combine_pieces g20 g10 g21 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg10) (by exact @boundg21) (by decide) (by decide)

def g17p1 : Rule (edge g17) :=
  labelled_rule g17 g20 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg20) (by exact @boundg1) (by decide) (by decide)

def g22 : Edges 13 := [(0,1), (0,4), (0,12), (1,3), (2,1), (4,10), (5,4), (5,6), (7,5), (8,5), (9,5), (11,0)]

noncomputable def middle3grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g22) 19 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g22) middle3grade 19 7 9 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,false,0), (8,5,false,0), (0,4,false,0), (1,0,true,0), (12,0,true,0), (3,1,true,0), (10,4,true,0), (2,1,false,0), (9,5,false,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g22) (edge g1) middle3grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g23 : Edges 11 := [(0,2), (1,0), (3,9), (4,3), (4,5), (6,4), (7,4), (8,4)]

def g24 : Edges 4 := [(0,2), (1,0)]

theorem boundg24 : Universal (edge g24) 4 :=
  LeafCertificates.relabel g24 PortBatch.g312 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg312) (by decide)

theorem boundg23 : Universal (edge g23) 11 :=
  combine_pieces g23 g3 g24 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 3]).get
    9 4 (by exact @boundg3) (by exact @boundg24) (by decide) (by decide)

def g22p0 : Rule (edge g22) :=
  labelled_rule g22 g1 g23 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg1) (by exact @boundg23) (by decide) (by decide)

def g25 : Edges 11 := [(0,1), (0,10), (1,3), (2,1), (4,5), (6,4), (7,4), (8,4), (9,0)]

def g26 : Edges 5 := [(0,1), (2,0), (3,0), (4,0)]

def g27 : Edges 6 := [(0,1), (0,5), (1,3), (2,1), (4,0)]

theorem boundg26 : Universal (edge g26) 7 :=
  LeafCertificates.relabel g26 PortPilot.g3 ([0, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

theorem boundg27 : Universal (edge g27) 7 :=
  LeafCertificates.relabel g27 PortBatch.g311 ([0, 1, 2, 3, 5, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg311) (by decide)

theorem boundg25 : Universal (edge g25) 12 :=
  combine_pieces g25 g26 g27 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 7 (by exact @boundg26) (by exact @boundg27) (by decide) (by decide)

def g22p4 : Rule (edge g22) :=
  labelled_rule g22 g25 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9, .inl 10]).get
    12 1 (by exact @boundg25) (by exact @boundg1) (by decide) (by decide)

def g28 : Edges 12 := [(0,1), (0,3), (0,11), (1,2), (3,9), (4,3), (4,5), (6,4), (7,4), (8,4), (10,0)]

noncomputable def middle4grade : Fin 12 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g28) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g28) middle4grade 17 7 8 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,false,0), (7,4,false,0), (0,3,false,0), (1,0,true,0), (11,0,true,0), (2,1,true,0), (9,3,true,0), (8,4,false,0), (10,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g28) (edge g1) middle4grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g29 : Edges 10 := [(0,1), (2,8), (3,2), (3,4), (5,3), (6,3), (7,3)]

def g30 : Edges 3 := [(0,1)]

theorem boundg30 : Universal (edge g30) 3 :=
  LeafCertificates.relabel g30 PortBatch.g117 ([0, 2, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

theorem boundg29 : Universal (edge g29) 10 :=
  combine_pieces g29 g3 g30 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 2]).get
    9 3 (by exact @boundg3) (by exact @boundg30) (by decide) (by decide)

def g28p0 : Rule (edge g28) :=
  labelled_rule g28 g1 g29 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inr (.inl 9)]).get
    1 10 (by exact @boundg1) (by exact @boundg29) (by decide) (by decide)

def g31 : Edges 10 := [(0,1), (0,9), (1,2), (3,4), (5,3), (6,3), (7,3), (8,0)]

theorem boundg31 : Universal (edge g31) 10 :=
  LeafCertificates.relabel g31 PortPilot.g96 ([1, 0, 9, 4, 8, 5, 6, 7, 3, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg96) (by decide)

def g28p3 : Rule (edge g28) :=
  labelled_rule g28 g31 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    10 1 (by exact @boundg31) (by exact @boundg1) (by decide) (by decide)

def g32 : Edges 11 := [(0,1), (0,2), (0,10), (2,8), (3,2), (3,4), (5,3), (6,3), (7,3), (9,0)]

noncomputable def middle5grade : Fin 11 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g32) 15 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g32) middle5grade 15 5 7 {3}
    [(2,3,true,0), (4,3,true,0), (0,2,false,0), (1,0,true,0), (10,0,true,0), (5,3,false,0), (8,2,true,0), (6,3,false,0), (7,3,false,0), (9,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g32) (edge g1) middle5grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g33 : Edges 9 := [(1,7), (2,1), (2,3), (4,2), (5,2), (6,2)]

def g34 : Edges 2 := []

theorem boundg34 : Universal (edge g34) 2 :=
  LeafCertificates.relabel g34 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg33 : Universal (edge g33) 9 :=
  combine_pieces g33 g3 g34 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1]).get
    9 2 (by exact @boundg3) (by exact @boundg34) (by decide) (by decide)

def g32p0 : Rule (edge g32) :=
  labelled_rule g32 g1 g33 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8)]).get
    1 9 (by exact @boundg1) (by exact @boundg33) (by decide) (by decide)

def g35 : Edges 9 := [(0,1), (0,8), (2,3), (4,2), (5,2), (6,2), (7,0)]

theorem boundg35 : Universal (edge g35) 10 :=
  LeafCertificates.relabel g35 PortBatch.g361 ([0, 7, 2, 6, 3, 4, 5, 1, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg361) (by decide)

def g32p2 : Rule (edge g32) :=
  labelled_rule g32 g35 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    10 1 (by exact @boundg35) (by exact @boundg1) (by decide) (by decide)

def g32p1 : Rule (edge g32) :=
  labelled_rule g32 g10 g5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 0 (by exact @boundg10) (by exact @boundg5) (by decide) (by decide)

def g36 : Edges 3 := []

def g37 : Edges 7 := [(0,1), (0,2), (0,6), (2,4), (5,0)]

theorem boundg36 : Universal (edge g36) 3 :=
  LeafCertificates.relabel g36 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g38 : Edges 6 := [(0,1), (0,2), (0,5), (2,3), (4,0)]

theorem boundg38 : Universal (edge g38) 8 :=
  LeafCertificates.relabel g38 PortPilot.g62 ([1, 2, 0, 5, 4, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg62) (by decide)

theorem boundg37 : Universal (edge g37) 8 :=
  combine_pieces g37 g38 g1 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg38) (by exact @boundg1) (by decide) (by decide)

def g32p3 : Rule (edge g32) :=
  labelled_rule g32 g36 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 8 (by exact @boundg36) (by exact @boundg37) (by decide) (by decide)

def g39 : Edges 10 := [(0,1), (0,2), (0,9), (2,7), (3,2), (3,4), (5,3), (6,3), (8,0)]

noncomputable def middle6grade : Fin 10 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g39) 14 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g39) middle6grade 14 5 7 {0}
    [(1,0,true,0), (2,0,true,0), (9,0,true,0), (3,2,false,0), (4,3,true,0), (7,2,true,0), (5,3,false,0), (6,3,false,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g39) (edge g1) middle6grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g40 : Edges 8 := [(1,6), (2,1), (2,3), (4,2), (5,2)]

def g41 : Edges 6 := [(0,5), (1,0), (1,2), (3,1), (4,1)]

theorem boundg41 : Universal (edge g41) 7 :=
  LeafCertificates.relabel g41 PortBatch.g116 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

theorem boundg40 : Universal (edge g40) 8 :=
  combine_pieces g40 g41 g34 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1]).get
    7 2 (by exact @boundg41) (by exact @boundg34) (by decide) (by decide)

def g39p0 : Rule (edge g39) :=
  labelled_rule g39 g1 g40 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg1) (by exact @boundg40) (by decide) (by decide)

def g42 : Edges 8 := [(0,1), (0,7), (2,3), (4,2), (5,2), (6,0)]

theorem boundg42 : Universal (edge g42) 9 :=
  LeafCertificates.relabel g42 PortBatch.g443 ([2, 3, 0, 1, 6, 7, 5, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg443) (by decide)

def g39p2 : Rule (edge g39) :=
  labelled_rule g39 g42 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7]).get
    9 1 (by exact @boundg42) (by exact @boundg1) (by decide) (by decide)

def g43 : Edges 9 := [(0,1), (0,8), (1,6), (2,1), (2,3), (4,2), (5,2), (7,0)]

def g43p0 : Rule (edge g43) :=
  labelled_rule g43 g1 g8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg1) (by exact @boundg8) (by decide) (by decide)

def g44 : Edges 6 := [(0,1), (0,5), (1,3), (4,0)]

theorem boundg44 : Universal (edge g44) 6 :=
  LeafCertificates.relabel g44 PortBatch.g231 ([0, 2, 3, 4, 5, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg231) (by decide)

def g43p2 : Rule (edge g43) :=
  labelled_rule g43 g34 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @boundg34) (by exact @boundg44) (by decide) (by decide)

def g45 : Edges 8 := [(0,1), (0,7), (1,5), (2,1), (2,3), (4,2), (6,0)]

noncomputable def middle7grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g45) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g45) middle7grade 10 4 5 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (3,2,true,0), (6,0,false,0), (4,2,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g45) (edge g1) middle7grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g46 : Edges 6 := [(0,4), (1,0), (1,2), (3,1)]

theorem boundg46 : Universal (edge g46) 6 :=
  LeafCertificates.relabel g46 g44 ([1, 0, 5, 4, 3, 2]).get false (by decide) (by decide) (by exact @boundg44) (by decide)

def g45p0 : Rule (edge g45) :=
  labelled_rule g45 g1 g46 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg1) (by exact @boundg46) (by decide) (by decide)

def g47 : Edges 6 := [(0,5), (1,2), (3,1), (4,0)]

def g48 : Edges 3 := [(0,2), (1,0)]

def g49 : Edges 3 := [(0,1), (2,0)]

theorem boundg48 : Universal (edge g48) 3 :=
  LeafCertificates.relabel g48 PortPilot.g22 ([0, 2, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

theorem boundg49 : Universal (edge g49) 3 :=
  LeafCertificates.relabel g49 g48 ([0, 2, 1]).get false (by decide) (by decide) (by exact @boundg48) (by decide)

theorem boundg47 : Universal (edge g47) 6 :=
  combine_pieces g47 g48 g49 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2]).get
    3 3 (by exact @boundg48) (by exact @boundg49) (by decide) (by decide)

def g45p1 : Rule (edge g45) :=
  labelled_rule g45 g47 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5]).get
    6 1 (by exact @boundg47) (by exact @boundg1) (by decide) (by decide)

def g50 : Edges 7 := [(0,1), (0,6), (1,4), (2,1), (3,2), (5,0)]

theorem boundg50 : Universal (edge g50) 8 :=
  LeafCertificates.relabel g50 PortPilot.g19 ([2, 1, 0, 6, 5, 4, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg19) (by decide)

def g45p3 : Rule (edge g45) :=
  labelled_rule g45 g50 g5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg50) (by exact @boundg5) (by decide) (by decide)

def g51 : Edges 7 := [(0,1), (0,6), (1,4), (2,1), (2,3), (5,0)]

theorem boundg51 : Universal (edge g51) 9 :=
  LeafCertificates.relabel g51 PortBatch.g517 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg517) (by decide)

def g45p4 : Rule (edge g45) :=
  labelled_rule g45 g5 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg5) (by exact @boundg51) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 10 :=
  ScoreSeed.by_scores ([g45p0, g45p1, g45p3, g45p4] : List (Rule (edge g45))).get 10 4 5 (by decide) middle7

def g43p4 : Rule (edge g43) :=
  labelled_rule g43 g5 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg5) (by exact @boundg45) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 12 :=
  by_window ([g43p0, g43p2, g43p4] : List (Rule (edge g43))).get 12 0 6 (by decide) (by decide)

def g39p1 : Rule (edge g39) :=
  labelled_rule g39 g43 g5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg43) (by exact @boundg5) (by decide) (by decide)

def g52 : Edges 9 := [(0,1), (0,2), (0,8), (2,6), (3,2), (3,4), (5,3), (7,0)]

theorem boundg52 : Universal (edge g52) 12 :=
  LeafCertificates.relabel g52 PortBatch.g102 ([3, 4, 2, 0, 1, 8, 7, 6, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg102) (by decide)

def g39p5 : Rule (edge g39) :=
  labelled_rule g39 g5 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg5) (by exact @boundg52) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 14 :=
  ScoreSeed.by_scores ([g39p0, g39p2, g39p1, g39p5] : List (Rule (edge g39))).get 14 5 7 (by decide) middle6

def g32p5 : Rule (edge g32) :=
  labelled_rule g32 g5 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg5) (by exact @boundg39) (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 15 :=
  ScoreSeed.by_scores ([g32p0, g32p2, g32p1, g32p3, g32p5] : List (Rule (edge g32))).get 15 5 7 (by decide) middle5

def g28p2 : Rule (edge g28) :=
  labelled_rule g28 g32 g5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg32) (by exact @boundg5) (by decide) (by decide)

def g53 : Edges 8 := [(0,1), (0,3), (0,7), (1,2), (3,5), (6,0)]

def g54 : Edges 7 := [(0,1), (0,3), (0,6), (1,2), (3,4), (5,0)]

noncomputable def middle8grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g54) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g54) middle8grade 9 4 4 {0}
    [(1,0,true,0), (3,0,true,0), (6,0,true,0), (2,1,true,0), (4,3,true,0), (5,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g54) (edge g1) middle8grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g55 : Edges 5 := [(0,1), (2,3)]

theorem boundg55 : Universal (edge g55) 5 :=
  LeafCertificates.relabel g55 PortBatch.g925 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg925) (by decide)

def g54p0 : Rule (edge g54) :=
  labelled_rule g54 g1 g55 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg1) (by exact @boundg55) (by decide) (by decide)

def g56 : Edges 5 := [(0,1), (0,4), (1,2), (3,0)]

theorem boundg56 : Universal (edge g56) 5 :=
  LeafCertificates.relabel g56 PortPilot.g20 ([1, 0, 4, 3, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

def g54p1 : Rule (edge g54) :=
  labelled_rule g54 g56 g1 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg56) (by exact @boundg1) (by decide) (by decide)

def g54p2 : Rule (edge g54) :=
  labelled_rule g54 g38 g5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg38) (by exact @boundg5) (by decide) (by decide)

def g57 : Edges 6 := [(0,1), (0,3), (0,5), (1,2), (3,4)]

def g58 : Edges 4 := [(0,1), (0,3), (1,2)]

theorem boundg58 : Universal (edge g58) 4 :=
  LeafCertificates.relabel g58 PortPilot.g29 ([1, 0, 3, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g57p1 : Rule (edge g57) :=
  labelled_rule g57 g58 g1 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3]).get
    4 1 (by exact @boundg58) (by exact @boundg1) (by decide) (by decide)

def g59 : Edges 5 := [(0,1), (0,2), (0,4), (2,3)]

theorem boundg59 : Universal (edge g59) 7 :=
  LeafCertificates.relabel g59 PortPilot.g64 ([1, 2, 0, 4, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def g57p2 : Rule (edge g57) :=
  labelled_rule g57 g59 g5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4]).get
    7 0 (by exact @boundg59) (by exact @boundg5) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 8 :=
  by_window ([g57p1, g57p2] : List (Rule (edge g57))).get 8 4 0 (by decide) (by decide)

def g54p5 : Rule (edge g54) :=
  labelled_rule g54 g5 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 8 (by exact @boundg5) (by exact @boundg57) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 9 :=
  ScoreSeed.by_scores ([g54p0, g54p1, g54p2, g54p5] : List (Rule (edge g54))).get 9 4 4 (by decide) middle8

theorem boundg53 : Universal (edge g53) 9 :=
  combine_pieces g53 g54 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5, .inl 6]).get
    9 1 (by exact @boundg54) (by exact @boundg1) (by decide) (by decide)

def g28p4 : Rule (edge g28) :=
  labelled_rule g28 g36 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 9 (by exact @boundg36) (by exact @boundg53) (by decide) (by decide)

def g60 : Edges 11 := [(0,1), (0,3), (0,10), (1,2), (3,8), (4,3), (4,5), (6,4), (7,4), (9,0)]

noncomputable def middle9grade : Fin 11 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g60) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g60) middle9grade 16 7 8 {0}
    [(1,0,true,0), (3,0,true,0), (10,0,true,0), (2,1,true,0), (8,3,true,0), (4,3,false,0), (5,4,true,0), (6,4,false,0), (7,4,false,0), (9,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g60) (edge g1) middle9grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g61 : Edges 9 := [(0,1), (2,7), (3,2), (3,4), (5,3), (6,3)]

theorem boundg61 : Universal (edge g61) 9 :=
  combine_pieces g61 g41 g30 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 2]).get
    7 3 (by exact @boundg41) (by exact @boundg30) (by decide) (by decide)

def g60p0 : Rule (edge g60) :=
  labelled_rule g60 g1 g61 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8)]).get
    1 9 (by exact @boundg1) (by exact @boundg61) (by decide) (by decide)

def g62 : Edges 9 := [(0,1), (0,8), (1,2), (3,4), (5,3), (6,3), (7,0)]

theorem boundg62 : Universal (edge g62) 9 :=
  combine_pieces g62 g11 g56 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4]).get
    5 5 (by exact @boundg11) (by exact @boundg56) (by decide) (by decide)

def g60p3 : Rule (edge g60) :=
  labelled_rule g60 g62 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    9 1 (by exact @boundg62) (by exact @boundg1) (by decide) (by decide)

def g60p2 : Rule (edge g60) :=
  labelled_rule g60 g39 g5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg39) (by exact @boundg5) (by decide) (by decide)

def g63 : Edges 10 := [(0,1), (0,3), (0,9), (1,2), (3,7), (4,3), (4,5), (6,4), (8,0)]

noncomputable def middle10grade : Fin 10 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g63) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g63) middle10grade 14 6 7 {0}
    [(1,0,true,0), (3,0,true,0), (9,0,true,0), (2,1,true,0), (4,3,false,0), (5,4,true,0), (7,3,true,0), (6,4,false,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g63) (edge g1) middle10grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g64 : Edges 8 := [(0,1), (2,6), (3,2), (3,4), (5,3)]

def g65 : Edges 2 := [(0,1)]

theorem boundg65 : Universal (edge g65) 2 :=
  LeafCertificates.relabel g65 g21 ([1, 0]).get false (by decide) (by decide) (by exact @boundg21) (by decide)

theorem boundg64 : Universal (edge g64) 8 :=
  combine_pieces g64 g65 g46 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    2 6 (by exact @boundg65) (by exact @boundg46) (by decide) (by decide)

def g63p0 : Rule (edge g63) :=
  labelled_rule g63 g1 g64 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg1) (by exact @boundg64) (by decide) (by decide)

def g66 : Edges 8 := [(0,1), (0,7), (1,2), (3,4), (5,3), (6,0)]

theorem boundg66 : Universal (edge g66) 8 :=
  combine_pieces g66 g56 g49 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg56) (by exact @boundg49) (by decide) (by decide)

def g63p3 : Rule (edge g63) :=
  labelled_rule g63 g66 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7]).get
    8 1 (by exact @boundg66) (by exact @boundg1) (by decide) (by decide)

def g63p2 : Rule (edge g63) :=
  labelled_rule g63 g52 g5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg52) (by exact @boundg5) (by decide) (by decide)

def g67 : Edges 9 := [(0,1), (0,3), (0,8), (1,2), (3,6), (4,3), (4,5), (7,0)]

noncomputable def middle11grade : Fin 9 → ℕ := ([6, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g67) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g67) middle11grade 12 5 6 {0}
    [(1,0,true,0), (3,0,true,0), (8,0,true,0), (4,3,false,0), (5,4,true,0), (2,1,true,0), (6,3,true,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g67) (edge g1) middle11grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g68 : Edges 7 := [(0,1), (2,5), (3,2), (3,4)]

def g69 : Edges 5 := [(0,3), (1,0), (1,2)]

theorem boundg69 : Universal (edge g69) 5 :=
  LeafCertificates.relabel g69 PortBatch.g518 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg518) (by decide)

theorem boundg68 : Universal (edge g68) 7 :=
  combine_pieces g68 g65 g69 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    2 5 (by exact @boundg65) (by exact @boundg69) (by decide) (by decide)

def g67p0 : Rule (edge g67) :=
  labelled_rule g67 g1 g68 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg1) (by exact @boundg68) (by decide) (by decide)

def g70 : Edges 7 := [(0,1), (0,6), (1,2), (3,4), (5,0)]

theorem boundg70 : Universal (edge g70) 7 :=
  LeafCertificates.relabel g70 PortPilot.g67 ([1, 0, 4, 5, 6, 3, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg67) (by decide)

def g67p3 : Rule (edge g67) :=
  labelled_rule g67 g70 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    7 1 (by exact @boundg70) (by exact @boundg1) (by decide) (by decide)

def g71 : Edges 8 := [(0,1), (0,2), (0,7), (2,5), (3,2), (3,4), (6,0)]

noncomputable def middle12grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g71) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g71) middle12grade 10 4 5 {0}
    [(1,0,true,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (7,0,true,0), (5,2,true,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g71) (edge g1) middle12grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g72 : Edges 6 := [(1,4), (2,1), (2,3)]

theorem boundg72 : Universal (edge g72) 6 :=
  LeafCertificates.relabel g72 PortBatch.g111 ([3, 2, 0, 1, 5, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg111) (by decide)

def g71p0 : Rule (edge g71) :=
  labelled_rule g71 g1 g72 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg1) (by exact @boundg72) (by decide) (by decide)

def g73 : Edges 6 := [(0,1), (0,5), (2,3), (4,0)]

theorem boundg73 : Universal (edge g73) 6 :=
  LeafCertificates.relabel g73 PortPilot.g15 ([1, 2, 5, 0, 4, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg15) (by decide)

def g71p2 : Rule (edge g71) :=
  labelled_rule g71 g73 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5]).get
    6 1 (by exact @boundg73) (by exact @boundg1) (by decide) (by decide)

def g71p1 : Rule (edge g71) :=
  labelled_rule g71 g51 g5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg51) (by exact @boundg5) (by decide) (by decide)

def g71p3 : Rule (edge g71) :=
  labelled_rule g71 g5 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg5) (by exact @boundg37) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 10 :=
  ScoreSeed.by_scores ([g71p0, g71p2, g71p1, g71p3] : List (Rule (edge g71))).get 10 4 5 (by decide) middle12

def g67p2 : Rule (edge g67) :=
  labelled_rule g67 g71 g5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg71) (by exact @boundg5) (by decide) (by decide)

def g67p4 : Rule (edge g67) :=
  labelled_rule g67 g5 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg5) (by exact @boundg53) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 12 :=
  ScoreSeed.by_scores ([g67p0, g67p3, g67p2, g67p4] : List (Rule (edge g67))).get 12 5 6 (by decide) middle11

def g63p6 : Rule (edge g63) :=
  labelled_rule g63 g5 g67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg5) (by exact @boundg67) (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 14 :=
  ScoreSeed.by_scores ([g63p0, g63p3, g63p2, g63p6] : List (Rule (edge g63))).get 14 6 7 (by decide) middle10

def g60p6 : Rule (edge g60) :=
  labelled_rule g60 g5 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg5) (by exact @boundg63) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 16 :=
  ScoreSeed.by_scores ([g60p0, g60p3, g60p2, g60p6] : List (Rule (edge g60))).get 16 7 8 (by decide) middle9

def g28p6 : Rule (edge g28) :=
  labelled_rule g28 g5 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg5) (by exact @boundg60) (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 17 :=
  ScoreSeed.by_scores ([g28p0, g28p3, g28p2, g28p4, g28p6] : List (Rule (edge g28))).get 17 7 8 (by decide) middle4

def g22p2 : Rule (edge g22) :=
  labelled_rule g22 g5 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg5) (by exact @boundg28) (by decide) (by decide)

def g74 : Edges 12 := [(0,1), (0,3), (0,11), (2,1), (3,9), (4,3), (4,5), (6,4), (7,4), (8,4), (10,0)]

noncomputable def middle13grade : Fin 12 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g74) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g74) middle13grade 17 7 8 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,false,0), (7,4,false,0), (0,3,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (9,3,true,0), (8,4,false,0), (10,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g74) (edge g1) middle13grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g75 : Edges 10 := [(1,0), (2,8), (3,2), (3,4), (5,3), (6,3), (7,3)]

theorem boundg75 : Universal (edge g75) 10 :=
  LeafCertificates.relabel g75 g29 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg29) (by decide)

def g74p0 : Rule (edge g74) :=
  labelled_rule g74 g1 g75 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inr (.inl 9)]).get
    1 10 (by exact @boundg1) (by exact @boundg75) (by decide) (by decide)

def g76 : Edges 10 := [(0,1), (0,9), (2,1), (3,4), (5,3), (6,3), (7,3), (8,0)]

def g77 : Edges 5 := [(0,1), (0,4), (2,1), (3,0)]

theorem boundg77 : Universal (edge g77) 5 :=
  LeafCertificates.relabel g77 PortBatch.g314 ([0, 1, 2, 4, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

theorem boundg76 : Universal (edge g76) 10 :=
  combine_pieces g76 g26 g77 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 5 (by exact @boundg26) (by exact @boundg77) (by decide) (by decide)

def g74p3 : Rule (edge g74) :=
  labelled_rule g74 g76 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    10 1 (by exact @boundg76) (by exact @boundg1) (by decide) (by decide)

def g78 : Edges 11 := [(0,2), (0,10), (2,8), (3,2), (3,4), (5,3), (6,3), (7,3), (9,0)]

theorem boundg78 : Universal (edge g78) 13 :=
  combine_pieces g78 g10 g1 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 1 (by exact @boundg10) (by exact @boundg1) (by decide) (by decide)

def g74p1 : Rule (edge g74) :=
  labelled_rule g74 g78 g5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg78) (by exact @boundg5) (by decide) (by decide)

def g74p2 : Rule (edge g74) :=
  labelled_rule g74 g5 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg5) (by exact @boundg32) (by decide) (by decide)

def g79 : Edges 8 := [(0,1), (0,3), (0,7), (2,1), (3,5), (6,0)]

def g80 : Edges 7 := [(0,1), (0,3), (0,6), (2,1), (3,4), (5,0)]

theorem boundg80 : Universal (edge g80) 9 :=
  LeafCertificates.relabel g80 PortBatch.g924 ([0, 3, 4, 1, 2, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg924) (by decide)

theorem boundg79 : Universal (edge g79) 9 :=
  combine_pieces g79 g80 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5, .inl 6]).get
    9 1 (by exact @boundg80) (by exact @boundg1) (by decide) (by decide)

def g74p4 : Rule (edge g74) :=
  labelled_rule g74 g36 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 9 (by exact @boundg36) (by exact @boundg79) (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 17 :=
  ScoreSeed.by_scores ([g74p0, g74p3, g74p1, g74p2, g74p4] : List (Rule (edge g74))).get 17 7 8 (by decide) middle13

def g22p3 : Rule (edge g22) :=
  labelled_rule g22 g74 g5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg74) (by exact @boundg5) (by decide) (by decide)

def g81 : Edges 9 := [(0,1), (0,4), (0,8), (1,3), (2,1), (4,6), (7,0)]

def g82 : Edges 8 := [(0,1), (0,4), (0,7), (1,3), (2,1), (4,5), (6,0)]

noncomputable def middle14grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g82) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g82) middle14grade 10 4 5 {0}
    [(1,0,true,0), (4,0,true,0), (7,0,true,0), (2,1,false,0), (5,4,true,0), (3,1,true,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g82) (edge g1) middle14grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g83 : Edges 6 := [(0,2), (1,0), (3,4)]

theorem boundg83 : Universal (edge g83) 6 :=
  LeafCertificates.relabel g83 PortBatch.g940 ([0, 5, 4, 2, 1, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg940) (by decide)

def g82p0 : Rule (edge g82) :=
  labelled_rule g82 g1 g83 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg1) (by exact @boundg83) (by decide) (by decide)

def g84 : Edges 6 := [(0,2), (0,5), (2,3), (4,0)]

theorem boundg84 : Universal (edge g84) 6 :=
  LeafCertificates.relabel g84 g46 ([1, 5, 0, 4, 3, 2]).get false (by decide) (by decide) (by exact @boundg46) (by decide)

def g82p1 : Rule (edge g82) :=
  labelled_rule g82 g84 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg84) (by exact @boundg1) (by decide) (by decide)

def g82p2 : Rule (edge g82) :=
  labelled_rule g82 g5 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg5) (by exact @boundg54) (by decide) (by decide)

def g82p3 : Rule (edge g82) :=
  labelled_rule g82 g80 g5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg80) (by exact @boundg5) (by decide) (by decide)

theorem boundg82 : Universal (edge g82) 10 :=
  ScoreSeed.by_scores ([g82p0, g82p1, g82p2, g82p3] : List (Rule (edge g82))).get 10 4 5 (by decide) middle14

theorem boundg81 : Universal (edge g81) 10 :=
  combine_pieces g81 g82 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @boundg82) (by exact @boundg1) (by decide) (by decide)

def g22p5 : Rule (edge g22) :=
  labelled_rule g22 g36 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 10 (by exact @boundg36) (by exact @boundg81) (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 19 :=
  ScoreSeed.by_scores ([g22p0, g22p4, g22p2, g22p3, g22p5] : List (Rule (edge g22))).get 19 7 9 (by decide) middle3

def g17p3 : Rule (edge g17) :=
  labelled_rule g17 g5 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg5) (by exact @boundg22) (by decide) (by decide)

def g85 : Edges 13 := [(0,1), (0,4), (0,12), (2,1), (3,2), (4,10), (5,4), (5,6), (7,5), (8,5), (9,5), (11,0)]

noncomputable def middle15grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g85) 19 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g85) middle15grade 19 7 9 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,false,0), (8,5,false,0), (0,4,false,0), (1,0,true,0), (12,0,true,0), (10,4,true,0), (2,1,false,0), (3,2,false,0), (9,5,false,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g85) (edge g1) middle15grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g86 : Edges 11 := [(1,0), (2,1), (3,9), (4,3), (4,5), (6,4), (7,4), (8,4)]

theorem boundg86 : Universal (edge g86) 11 :=
  LeafCertificates.relabel g86 g23 ([2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @boundg23) (by decide)

def g85p0 : Rule (edge g85) :=
  labelled_rule g85 g1 g86 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg1) (by exact @boundg86) (by decide) (by decide)

def g85p1 : Rule (edge g85) :=
  labelled_rule g85 g20 g5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg20) (by exact @boundg5) (by decide) (by decide)

def g85p3 : Rule (edge g85) :=
  labelled_rule g85 g5 g74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg5) (by exact @boundg74) (by decide) (by decide)

def g87 : Edges 11 := [(0,1), (0,10), (2,1), (3,2), (4,5), (6,4), (7,4), (8,4), (9,0)]

def g88 : Edges 6 := [(0,1), (0,5), (2,1), (3,2), (4,0)]

theorem boundg88 : Universal (edge g88) 7 :=
  LeafCertificates.relabel g88 PortBatch.g315 ([0, 1, 2, 3, 5, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg315) (by decide)

theorem boundg87 : Universal (edge g87) 12 :=
  combine_pieces g87 g26 g88 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 7 (by exact @boundg26) (by exact @boundg88) (by decide) (by decide)

def g85p4 : Rule (edge g85) :=
  labelled_rule g85 g87 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9, .inl 10]).get
    12 1 (by exact @boundg87) (by exact @boundg1) (by decide) (by decide)

def g89 : Edges 9 := [(0,1), (0,4), (0,8), (2,1), (3,2), (4,6), (7,0)]

def g90 : Edges 8 := [(0,1), (0,4), (0,7), (2,1), (3,2), (4,5), (6,0)]

noncomputable def middle16grade : Fin 8 → ℕ := ([0, 0, 0, 0, 5, 0, 0, 0]).get

theorem middle16 : PortOrder.Middle (edge g90) 10 3 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g90) middle16grade 10 3 5 {4}
    [(0,4,false,0), (1,0,true,0), (7,0,true,0), (2,1,false,0), (3,2,false,0), (5,4,true,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g90) (edge g1) middle16grade {4} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g91 : Edges 6 := [(1,0), (2,1), (3,4)]

theorem boundg91 : Universal (edge g91) 6 :=
  LeafCertificates.relabel g91 g83 ([2, 0, 1, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg83) (by decide)

def g90p0 : Rule (edge g90) :=
  labelled_rule g90 g1 g91 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg1) (by exact @boundg91) (by decide) (by decide)

def g92 : Edges 7 := [(0,3), (0,6), (2,1), (3,4), (5,0)]

theorem boundg92 : Universal (edge g92) 7 :=
  LeafCertificates.relabel g92 g70 ([0, 4, 3, 1, 2, 5, 6]).get false (by decide) (by decide) (by exact @boundg70) (by decide)

def g90p1 : Rule (edge g90) :=
  labelled_rule g90 g92 g5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg92) (by exact @boundg5) (by decide) (by decide)

def g90p3 : Rule (edge g90) :=
  labelled_rule g90 g5 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg5) (by exact @boundg80) (by decide) (by decide)

theorem boundg90 : Universal (edge g90) 10 :=
  ScoreSeed.by_scores ([g90p0, g90p1, g90p3] : List (Rule (edge g90))).get 10 3 5 (by decide) middle16

theorem boundg89 : Universal (edge g89) 10 :=
  combine_pieces g89 g90 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @boundg90) (by exact @boundg1) (by decide) (by decide)

def g85p5 : Rule (edge g85) :=
  labelled_rule g85 g36 g89 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 10 (by exact @boundg36) (by exact @boundg89) (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 19 :=
  ScoreSeed.by_scores ([g85p0, g85p1, g85p3, g85p4, g85p5] : List (Rule (edge g85))).get 19 7 9 (by decide) middle15

def g17p4 : Rule (edge g17) :=
  labelled_rule g17 g85 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg85) (by exact @boundg5) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 22 :=
  ScoreSeed.by_scores ([g17p0, g17p1, g17p3, g17p4] : List (Rule (edge g17))).get 22 9 11 (by decide) middle2

def g12p3 : Rule (edge g12) :=
  labelled_rule g12 g5 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg5) (by exact @boundg17) (by decide) (by decide)

def g93 : Edges 14 := [(0,1), (0,5), (0,13), (2,1), (3,2), (4,2), (5,11), (6,5), (6,7), (8,6), (9,6), (10,6), (12,0)]

noncomputable def middle17grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle17 : PortOrder.Middle (edge g93) 22 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g93) middle17grade 22 8 11 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,false,0), (9,6,false,0), (0,5,false,0), (11,5,true,0), (1,0,true,0), (13,0,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (10,6,false,0), (12,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g93) (edge g1) middle17grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g94 : Edges 12 := [(1,0), (2,1), (3,1), (4,10), (5,4), (5,6), (7,5), (8,5), (9,5)]

def g95 : Edges 5 := [(1,0), (2,1), (3,1)]

theorem boundg95 : Universal (edge g95) 5 :=
  LeafCertificates.relabel g95 PortBatch.g350 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

theorem boundg94 : Universal (edge g94) 12 :=
  combine_pieces g94 g3 g95 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    9 5 (by exact @boundg3) (by exact @boundg95) (by decide) (by decide)

def g93p0 : Rule (edge g93) :=
  labelled_rule g93 g1 g94 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg1) (by exact @boundg94) (by decide) (by decide)

def g93p1 : Rule (edge g93) :=
  labelled_rule g93 g15 g5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg15) (by exact @boundg5) (by decide) (by decide)

def g93p3 : Rule (edge g93) :=
  labelled_rule g93 g5 g85 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg5) (by exact @boundg85) (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 22 :=
  ScoreSeed.by_scores ([g93p0, g93p1, g93p3] : List (Rule (edge g93))).get 22 8 11 (by decide) middle17

def g12p5 : Rule (edge g12) :=
  labelled_rule g12 g93 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg93) (by exact @boundg5) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 24 :=
  ScoreSeed.by_scores ([g12p0, g12p1, g12p3, g12p5] : List (Rule (edge g12))).get 24 10 12 (by decide) middle1

def g6p3 : Rule (edge g6) :=
  labelled_rule g6 g12 g5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg12) (by exact @boundg5) (by decide) (by decide)

def g96 : Edges 15 := [(0,1), (0,6), (0,14), (1,5), (2,1), (2,3), (4,2), (6,12), (7,6), (7,8), (9,7), (10,7), (11,7), (13,0)]

noncomputable def middle18grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle18 : PortOrder.Middle (edge g96) 23 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g96) middle18grade 23 10 12 {7}
    [(6,7,true,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (0,6,false,0), (12,6,true,0), (1,0,true,0), (14,0,true,0), (2,1,false,0), (3,2,true,0), (5,1,true,0), (4,2,false,0), (13,0,false,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g96) (edge g1) middle18grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g97 : Edges 13 := [(0,4), (1,0), (1,2), (3,1), (5,11), (6,5), (6,7), (8,6), (9,6), (10,6)]

theorem boundg97 : Universal (edge g97) 13 :=
  combine_pieces g97 g3 g46 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5]).get
    9 6 (by exact @boundg3) (by exact @boundg46) (by decide) (by decide)

def g96p0 : Rule (edge g96) :=
  labelled_rule g96 g1 g97 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12)]).get
    1 13 (by exact @boundg1) (by exact @boundg97) (by decide) (by decide)

def g98 : Edges 13 := [(0,4), (0,12), (1,2), (3,1), (4,10), (5,4), (5,6), (7,5), (8,5), (9,5), (11,0)]

theorem boundg98 : Universal (edge g98) 13 :=
  combine_pieces g98 g10 g49 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 3 (by exact @boundg10) (by exact @boundg49) (by decide) (by decide)

def g96p1 : Rule (edge g96) :=
  labelled_rule g96 g98 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 1 (by exact @boundg98) (by exact @boundg1) (by decide) (by decide)

def g96p3 : Rule (edge g96) :=
  labelled_rule g96 g17 g5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg17) (by exact @boundg5) (by decide) (by decide)

def g99 : Edges 14 := [(0,1), (0,5), (0,13), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (8,6), (9,6), (10,6), (12,0)]

noncomputable def middle19grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle19 : PortOrder.Middle (edge g99) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g99) middle19grade 22 9 11 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,false,0), (9,6,false,0), (0,5,false,0), (1,0,true,0), (13,0,true,0), (2,1,false,0), (3,2,true,0), (11,5,true,0), (4,1,true,0), (10,6,false,0), (12,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g99) (edge g1) middle19grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g100 : Edges 12 := [(0,3), (1,0), (1,2), (4,10), (5,4), (5,6), (7,5), (8,5), (9,5)]

theorem boundg100 : Universal (edge g100) 12 :=
  combine_pieces g100 g3 g69 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    9 5 (by exact @boundg3) (by exact @boundg69) (by decide) (by decide)

def g99p0 : Rule (edge g99) :=
  labelled_rule g99 g1 g100 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg1) (by exact @boundg100) (by decide) (by decide)

def g101 : Edges 12 := [(0,3), (0,11), (1,2), (3,9), (4,3), (4,5), (6,4), (7,4), (8,4), (10,0)]

theorem boundg101 : Universal (edge g101) 13 :=
  LeafCertificates.relabel g101 g20 ([0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg20) (by decide)

def g99p1 : Rule (edge g99) :=
  labelled_rule g99 g101 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg101) (by exact @boundg1) (by decide) (by decide)

def g102 : Edges 13 := [(0,1), (0,4), (0,12), (1,3), (4,10), (5,4), (5,6), (7,5), (8,5), (9,5), (11,0)]

theorem boundg102 : Universal (edge g102) 17 :=
  combine_pieces g102 g28 g1 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 1 (by exact @boundg28) (by exact @boundg1) (by decide) (by decide)

def g99p2 : Rule (edge g99) :=
  labelled_rule g99 g5 g102 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @boundg5) (by exact @boundg102) (by decide) (by decide)

def g99p3 : Rule (edge g99) :=
  labelled_rule g99 g22 g5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg22) (by exact @boundg5) (by decide) (by decide)

theorem boundg99 : Universal (edge g99) 22 :=
  ScoreSeed.by_scores ([g99p0, g99p1, g99p2, g99p3] : List (Rule (edge g99))).get 22 9 11 (by decide) middle19

def g96p4 : Rule (edge g96) :=
  labelled_rule g96 g5 g99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg5) (by exact @boundg99) (by decide) (by decide)

theorem boundg96 : Universal (edge g96) 23 :=
  ScoreSeed.by_scores ([g96p0, g96p1, g96p3, g96p4] : List (Rule (edge g96))).get 23 10 12 (by decide) middle18

def g6p4 : Rule (edge g6) :=
  labelled_rule g6 g5 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 23 (by exact @boundg5) (by exact @boundg96) (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 25 :=
  ScoreSeed.by_scores ([g6p0, g6p1, g6p3, g6p4] : List (Rule (edge g6))).get 25 10 13 (by decide) middle0

def g0p4 : Rule (edge g0) :=
  labelled_rule g0 g5 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 25 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

theorem fixed028385236n1 : Universal (edge g0) 32 :=
  by_window ([g0p0, g0p4] : List (Rule (edge g0))).get 32 0 16 (by decide) (by decide)

theorem short028385236n1 : Universal (LeafTransfer.Add (edge PortBatch.entry028385236.tree) 0 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry028385236.tree 0 true g0 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false (by decide) (by decide) (by decide) (by exact @fixed028385236n1) (by decide)

def g103 : Edges 17 := [(0,14), (0,15), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (7,1), (8,1), (9,0), (10,9), (11,9), (12,9), (13,9), (16,0)]

def g104 : Edges 14 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,0), (7,0), (9,8), (10,8), (11,8), (12,8)]

def g105 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,0), (7,0)]

def g106 : Edges 6 := [(1,0), (2,0), (3,0), (4,0)]

theorem boundg105 : Universal (edge g105) 12 :=
  LeafCertificates.relabel g105 PortBatch.g837 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg837) (by decide)

theorem boundg106 : Universal (edge g106) 8 :=
  LeafCertificates.relabel g106 PortBatch.g618 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg618) (by decide)

theorem boundg104 : Universal (edge g104) 16 :=
  combine_pieces g104 g105 g106 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    12 8 (by exact @boundg105) (by exact @boundg106) (by decide) (by decide)

def g103p0 : Rule (edge g103) :=
  labelled_rule g103 g104 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 0), .inr (.inl 1), .inl 13]).get
    16 2 (by exact @boundg104) (by exact @boundg34) (by decide) (by decide)

def g107 : Edges 16 := [(0,13), (0,14), (1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,1), (8,0), (9,8), (10,8), (11,8), (12,8), (15,0)]

noncomputable def middle20grade : Fin 16 → ℕ := ([13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle20 : PortOrder.Middle (edge g107) 26 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g107) middle20grade 26 11 14 {0}
    [(1,0,false,0), (8,0,false,0), (15,0,false,0), (2,1,true,0), (6,1,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (12,8,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,1,false,0), (13,0,true,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g107) (edge g1) middle20grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g108 : Edges 13 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,0), (8,7), (9,7), (10,7), (11,7)]

def g109 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,0)]

theorem boundg109 : Universal (edge g109) 10 :=
  LeafCertificates.relabel g109 PortBatch.g843 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg108 : Universal (edge g108) 15 :=
  combine_pieces g108 g109 g106 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 8 (by exact @boundg109) (by exact @boundg106) (by decide) (by decide)

def g107p0 : Rule (edge g107) :=
  labelled_rule g107 g108 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inr (.inl 1), .inl 12]).get
    15 2 (by exact @boundg108) (by exact @boundg34) (by decide) (by decide)

def g110 : Edges 13 := [(0,10), (0,11), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,5), (12,0)]

def g111 : Edges 9 := [(0,6), (0,7), (1,0), (2,1), (3,1), (4,1), (5,1), (8,0)]

def g112 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg111 : Universal (edge g111) 13 :=
  LeafCertificates.relabel g111 PortBatch.g891 ([0, 2, 3, 4, 5, 6, 7, 8, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg891) (by decide)

theorem boundg112 : Universal (edge g112) 6 :=
  LeafCertificates.relabel g112 PortPilot.g40 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg110 : Universal (edge g110) 15 :=
  combine_pieces g110 g111 g112 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @boundg111) (by exact @boundg112) (by decide) (by decide)

def g107p1 : Rule (edge g107) :=
  labelled_rule g107 g34 g110 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    2 15 (by exact @boundg34) (by exact @boundg110) (by decide) (by decide)

def g113 : Edges 15 := [(0,12), (0,13), (1,0), (1,2), (2,3), (2,4), (5,1), (6,1), (7,0), (8,7), (9,7), (10,7), (11,7), (14,0)]

noncomputable def middle21grade : Fin 15 → ℕ := ([11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle21 : PortOrder.Middle (edge g113) 23 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g113) middle21grade 23 10 12 {0}
    [(1,0,false,0), (7,0,false,0), (14,0,false,0), (2,1,true,0), (5,1,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (3,2,true,0), (4,2,true,0), (6,1,false,0), (12,0,true,0), (13,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g113) (edge g1) middle21grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g114 : Edges 12 := [(0,1), (1,2), (1,3), (4,0), (5,0), (7,6), (8,6), (9,6), (10,6)]

def g115 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g116 : Edges 7 := [(0,1), (1,2), (1,3), (4,0), (5,0)]

theorem boundg115 : Universal (edge g115) 8 :=
  LeafCertificates.relabel g115 PortBatch.g84 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

def g117 : Edges 6 := [(0,1), (1,2), (1,3), (4,0), (5,0)]

theorem boundg117 : Universal (edge g117) 8 :=
  LeafCertificates.relabel g117 PortBatch.g847 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg116 : Universal (edge g116) 8 :=
  combine_pieces g116 g117 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    8 1 (by exact @boundg117) (by exact @boundg1) (by decide) (by decide)

theorem boundg114 : Universal (edge g114) 13 :=
  combine_pieces g114 g115 g116 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6]).get
    8 8 (by exact @boundg115) (by exact @boundg116) (by decide) (by decide)

def g113p0 : Rule (edge g113) :=
  labelled_rule g113 g114 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inr (.inl 1), .inl 11]).get
    13 2 (by exact @boundg114) (by exact @boundg34) (by decide) (by decide)

def g118 : Edges 12 := [(0,9), (0,10), (1,2), (1,3), (4,0), (5,4), (6,4), (7,4), (8,4), (11,0)]

def g119 : Edges 3 := [(0,1), (0,2)]

theorem boundg119 : Universal (edge g119) 4 :=
  LeafCertificates.relabel g119 g16 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg16) (by decide)

theorem boundg118 : Universal (edge g118) 13 :=
  combine_pieces g118 g111 g119 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 4 (by exact @boundg111) (by exact @boundg119) (by decide) (by decide)

def g113p1 : Rule (edge g113) :=
  labelled_rule g113 g34 g118 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 13 (by exact @boundg34) (by exact @boundg118) (by decide) (by decide)

def g120 : Edges 14 := [(0,11), (0,12), (1,0), (1,2), (2,3), (4,1), (5,1), (6,0), (7,6), (8,6), (9,6), (10,6), (13,0)]

noncomputable def middle22grade : Fin 14 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle22 : PortOrder.Middle (edge g120) 21 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g120) middle22grade 21 10 11 {0}
    [(1,0,false,0), (6,0,false,0), (13,0,false,0), (2,1,true,0), (4,1,false,0), (5,1,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (10,6,false,0), (3,2,true,0), (11,0,true,0), (12,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g120) (edge g1) middle22grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g121 : Edges 11 := [(0,1), (1,2), (3,0), (4,0), (6,5), (7,5), (8,5), (9,5)]

def g122 : Edges 6 := [(0,1), (1,2), (3,0), (4,0)]

theorem boundg122 : Universal (edge g122) 6 :=
  LeafCertificates.relabel g122 g14 ([1, 0, 4, 2, 3, 5]).get false (by decide) (by decide) (by exact @boundg14) (by decide)

theorem boundg121 : Universal (edge g121) 11 :=
  combine_pieces g121 g115 g122 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5]).get
    8 6 (by exact @boundg115) (by exact @boundg122) (by decide) (by decide)

def g120p0 : Rule (edge g120) :=
  labelled_rule g120 g121 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inr (.inl 1), .inl 10]).get
    11 2 (by exact @boundg121) (by exact @boundg34) (by decide) (by decide)

def g123 : Edges 11 := [(0,8), (0,9), (1,2), (3,0), (4,3), (5,3), (6,3), (7,3), (10,0)]

theorem boundg123 : Universal (edge g123) 13 :=
  combine_pieces g123 g111 g65 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 2 (by exact @boundg111) (by exact @boundg65) (by decide) (by decide)

def g120p1 : Rule (edge g120) :=
  labelled_rule g120 g34 g123 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 13 (by exact @boundg34) (by exact @boundg123) (by decide) (by decide)

def g124 : Edges 13 := [(0,10), (0,11), (1,0), (1,2), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,5), (12,0)]

noncomputable def middle23grade : Fin 13 → ℕ := ([9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle23 : PortOrder.Middle (edge g124) 19 9 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g124) middle23grade 19 9 9 {0}
    [(10,0,true,0), (1,0,false,0), (5,0,false,0), (12,0,false,0), (2,1,true,0), (3,1,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (9,5,false,0), (4,1,false,0), (11,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g124) (edge g1) middle23grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g125 : Edges 10 := [(0,1), (2,0), (3,0), (5,4), (6,4), (7,4), (8,4)]

def g126 : Edges 5 := [(0,1), (2,0), (3,0)]

theorem boundg126 : Universal (edge g126) 5 :=
  LeafCertificates.relabel g126 g95 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg95) (by decide)

theorem boundg125 : Universal (edge g125) 10 :=
  combine_pieces g125 g115 g126 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4]).get
    8 5 (by exact @boundg115) (by exact @boundg126) (by decide) (by decide)

def g124p0 : Rule (edge g124) :=
  labelled_rule g124 g125 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inr (.inl 1), .inl 9]).get
    10 2 (by exact @boundg125) (by exact @boundg34) (by decide) (by decide)

def g127 : Edges 4 := []

def g128 : Edges 8 := [(0,5), (0,6), (1,0), (1,2), (3,1), (4,1), (7,0)]

theorem boundg127 : Universal (edge g127) 4 :=
  LeafCertificates.relabel g127 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

def g128p0 : Rule (edge g128) :=
  labelled_rule g128 g126 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4]).get
    5 2 (by exact @boundg126) (by exact @boundg34) (by decide) (by decide)

def g129 : Edges 5 := [(0,2), (0,3), (4,0)]

theorem boundg129 : Universal (edge g129) 5 :=
  LeafCertificates.relabel g129 g126 ([0, 4, 2, 3, 1]).get true (by decide) (by decide) (by exact @boundg126) (by decide)

def g128p1 : Rule (edge g128) :=
  labelled_rule g128 g34 g129 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @boundg34) (by exact @boundg129) (by decide) (by decide)

theorem boundg128 : Universal (edge g128) 10 :=
  by_window ([g128p0, g128p1] : List (Rule (edge g128))).get 10 2 2 (by decide) (by decide)

def g124p5 : Rule (edge g124) :=
  labelled_rule g124 g127 g128 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @boundg127) (by exact @boundg128) (by decide) (by decide)

def g130 : Edges 10 := [(0,7), (0,8), (2,0), (3,2), (4,2), (5,2), (6,2), (9,0)]

theorem boundg130 : Universal (edge g130) 13 :=
  combine_pieces g130 g111 g1 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 1 (by exact @boundg111) (by exact @boundg1) (by decide) (by decide)

def g124p1 : Rule (edge g124) :=
  labelled_rule g124 g34 g130 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 13 (by exact @boundg34) (by exact @boundg130) (by decide) (by decide)

def g131 : Edges 12 := [(0,9), (0,10), (1,0), (2,1), (3,1), (4,0), (5,4), (6,4), (7,4), (8,4), (11,0)]

noncomputable def middle24grade : Fin 12 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle24 : PortOrder.Middle (edge g131) 17 8 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g131) middle24grade 17 8 8 {0}
    [(1,0,false,0), (4,0,false,0), (11,0,false,0), (2,1,false,0), (3,1,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (8,4,false,0), (9,0,true,0), (10,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g131) (edge g1) middle24grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g132 : Edges 9 := [(1,0), (2,0), (4,3), (5,3), (6,3), (7,3)]

def g133 : Edges 4 := [(1,0), (2,0)]

theorem boundg133 : Universal (edge g133) 4 :=
  LeafCertificates.relabel g133 PortBatch.g550 ([1, 2, 3, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

theorem boundg132 : Universal (edge g132) 9 :=
  combine_pieces g132 g115 g133 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    8 4 (by exact @boundg115) (by exact @boundg133) (by decide) (by decide)

def g131p0 : Rule (edge g131) :=
  labelled_rule g131 g132 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1), .inl 8]).get
    9 2 (by exact @boundg132) (by exact @boundg34) (by decide) (by decide)

def g134 : Edges 7 := [(0,4), (0,5), (1,0), (2,1), (3,1), (6,0)]

def g134p0 : Rule (edge g134) :=
  labelled_rule g134 g133 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3]).get
    4 2 (by exact @boundg133) (by exact @boundg34) (by decide) (by decide)

def g135 : Edges 4 := [(0,1), (0,2), (3,0)]

theorem boundg135 : Universal (edge g135) 5 :=
  LeafCertificates.relabel g135 g11 ([0, 2, 3, 1]).get true (by decide) (by decide) (by exact @boundg11) (by decide)

def g134p1 : Rule (edge g134) :=
  labelled_rule g134 g34 g135 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    2 5 (by exact @boundg34) (by exact @boundg135) (by decide) (by decide)

theorem boundg134 : Universal (edge g134) 9 :=
  by_window ([g134p0, g134p1] : List (Rule (edge g134))).get 9 2 2 (by decide) (by decide)

def g131p4 : Rule (edge g131) :=
  labelled_rule g131 g127 g134 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 9 (by exact @boundg127) (by exact @boundg134) (by decide) (by decide)

def g131p1 : Rule (edge g131) :=
  labelled_rule g131 g34 g111 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 13 (by exact @boundg34) (by exact @boundg111) (by decide) (by decide)

def g136 : Edges 11 := [(0,8), (0,9), (1,0), (2,1), (3,0), (4,3), (5,3), (6,3), (7,3), (10,0)]

def g137 : Edges 8 := [(1,0), (3,2), (4,2), (5,2), (6,2)]

theorem boundg137 : Universal (edge g137) 8 :=
  LeafCertificates.relabel g137 PortBatch.g528 ([0, 1, 3, 2, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg528) (by decide)

def g136p0 : Rule (edge g136) :=
  labelled_rule g136 g137 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inl 7]).get
    8 2 (by exact @boundg137) (by exact @boundg34) (by decide) (by decide)

def g138 : Edges 6 := [(0,3), (0,4), (1,0), (2,1), (5,0)]

theorem boundg138 : Universal (edge g138) 7 :=
  LeafCertificates.relabel g138 g41 ([1, 0, 5, 3, 4, 2]).get true (by decide) (by decide) (by exact @boundg41) (by decide)

def g136p3 : Rule (edge g136) :=
  labelled_rule g136 g127 g138 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg127) (by exact @boundg138) (by decide) (by decide)

theorem boundg136 : Universal (edge g136) 15 :=
  by_window ([g136p0, g136p3] : List (Rule (edge g136))).get 15 4 2 (by decide) (by decide)

def g131p2 : Rule (edge g131) :=
  labelled_rule g131 g5 g136 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg5) (by exact @boundg136) (by decide) (by decide)

def g139 : Edges 11 := [(0,9), (1,0), (2,1), (3,1), (4,0), (5,4), (6,4), (7,4), (8,4), (10,0)]

def g140 : Edges 6 := [(0,4), (1,0), (2,1), (3,1), (5,0)]

theorem boundg140 : Universal (edge g140) 7 :=
  LeafCertificates.relabel g140 PortBatch.g333 ([1, 0, 4, 5, 3, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg333) (by decide)

def g139p4 : Rule (edge g139) :=
  labelled_rule g139 g127 g140 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg127) (by exact @boundg140) (by decide) (by decide)

def g141 : Edges 8 := [(0,6), (1,0), (2,1), (3,1), (4,1), (5,1), (7,0)]

def g141p1 : Rule (edge g141) :=
  labelled_rule g141 g127 g49 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2)]).get
    4 3 (by exact @boundg127) (by exact @boundg49) (by decide) (by decide)

def g141p0 : Rule (edge g141) :=
  labelled_rule g141 g106 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5]).get
    8 1 (by exact @boundg106) (by exact @boundg1) (by decide) (by decide)

theorem boundg141 : Universal (edge g141) 11 :=
  by_window ([g141p1, g141p0] : List (Rule (edge g141))).get 11 4 1 (by decide) (by decide)

def g139p1 : Rule (edge g139) :=
  labelled_rule g139 g34 g141 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 11 (by exact @boundg34) (by exact @boundg141) (by decide) (by decide)

def g142 : Edges 10 := [(0,8), (1,0), (2,1), (3,0), (4,3), (5,3), (6,3), (7,3), (9,0)]

def g142p0 : Rule (edge g142) :=
  labelled_rule g142 g137 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7]).get
    8 1 (by exact @boundg137) (by exact @boundg1) (by decide) (by decide)

def g143 : Edges 5 := [(0,3), (1,0), (2,1), (4,0)]

theorem boundg143 : Universal (edge g143) 5 :=
  LeafCertificates.relabel g143 g56 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg56) (by decide)

def g142p3 : Rule (edge g142) :=
  labelled_rule g142 g127 g143 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @boundg127) (by exact @boundg143) (by decide) (by decide)

theorem boundg142 : Universal (edge g142) 13 :=
  by_window ([g142p0, g142p3] : List (Rule (edge g142))).get 13 4 1 (by decide) (by decide)

def g139p2 : Rule (edge g139) :=
  labelled_rule g139 g5 g142 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg5) (by exact @boundg142) (by decide) (by decide)

theorem boundg139 : Universal (edge g139) 15 :=
  by_window ([g139p4, g139p1, g139p2] : List (Rule (edge g139))).get 15 0 7 (by decide) (by decide)

def g131p9 : Rule (edge g131) :=
  labelled_rule g131 g139 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10]).get
    15 0 (by exact @boundg139) (by exact @boundg5) (by decide) (by decide)

theorem boundg131 : Universal (edge g131) 17 :=
  ScoreSeed.by_scores ([g131p0, g131p4, g131p1, g131p2, g131p9] : List (Rule (edge g131))).get 17 8 8 (by decide) middle24

def g124p2 : Rule (edge g124) :=
  labelled_rule g124 g131 g5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg131) (by exact @boundg5) (by decide) (by decide)

def g144 : Edges 12 := [(0,9), (0,10), (1,0), (1,2), (3,1), (4,0), (5,4), (6,4), (7,4), (8,4), (11,0)]

noncomputable def middle25grade : Fin 12 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle25 : PortOrder.Middle (edge g144) 17 8 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g144) middle25grade 17 8 8 {0}
    [(9,0,true,0), (1,0,false,0), (4,0,false,0), (11,0,false,0), (2,1,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (8,4,false,0), (3,1,false,0), (10,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g144) (edge g1) middle25grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g145 : Edges 9 := [(0,1), (2,0), (4,3), (5,3), (6,3), (7,3)]

theorem boundg145 : Universal (edge g145) 9 :=
  LeafCertificates.relabel g145 PortBatch.g910 ([0, 2, 1, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg910) (by decide)

def g144p0 : Rule (edge g144) :=
  labelled_rule g144 g145 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1), .inl 8]).get
    9 2 (by exact @boundg145) (by exact @boundg34) (by decide) (by decide)

def g146 : Edges 7 := [(0,4), (0,5), (1,0), (1,2), (3,1), (6,0)]

theorem boundg146 : Universal (edge g146) 9 :=
  LeafCertificates.relabel g146 PortBatch.g345 ([0, 1, 2, 3, 5, 6, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg345) (by decide)

def g144p4 : Rule (edge g144) :=
  labelled_rule g144 g127 g146 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 9 (by exact @boundg127) (by exact @boundg146) (by decide) (by decide)

def g144p1 : Rule (edge g144) :=
  labelled_rule g144 g1 g130 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 13 (by exact @boundg1) (by exact @boundg130) (by decide) (by decide)

def g144p2 : Rule (edge g144) :=
  labelled_rule g144 g136 g5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg136) (by exact @boundg5) (by decide) (by decide)

def g147 : Edges 11 := [(0,8), (0,9), (1,0), (1,2), (3,0), (4,3), (5,3), (6,3), (7,3), (10,0)]

def g148 : Edges 8 := [(0,1), (3,2), (4,2), (5,2), (6,2)]

theorem boundg148 : Universal (edge g148) 8 :=
  LeafCertificates.relabel g148 g137 ([1, 0, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg137) (by decide)

def g147p0 : Rule (edge g147) :=
  labelled_rule g147 g148 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inl 7]).get
    8 2 (by exact @boundg148) (by exact @boundg34) (by decide) (by decide)

def g149 : Edges 6 := [(0,3), (0,4), (1,0), (1,2), (5,0)]

theorem boundg149 : Universal (edge g149) 7 :=
  LeafCertificates.relabel g149 PortBatch.g352 ([0, 1, 2, 4, 5, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg352) (by decide)

def g147p3 : Rule (edge g147) :=
  labelled_rule g147 g127 g149 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg127) (by exact @boundg149) (by decide) (by decide)

theorem boundg147 : Universal (edge g147) 15 :=
  by_window ([g147p0, g147p3] : List (Rule (edge g147))).get 15 4 2 (by decide) (by decide)

def g144p3 : Rule (edge g144) :=
  labelled_rule g144 g5 g147 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg5) (by exact @boundg147) (by decide) (by decide)

theorem boundg144 : Universal (edge g144) 17 :=
  ScoreSeed.by_scores ([g144p0, g144p4, g144p1, g144p2, g144p3] : List (Rule (edge g144))).get 17 8 8 (by decide) middle25

def g124p3 : Rule (edge g124) :=
  labelled_rule g124 g5 g144 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg5) (by exact @boundg144) (by decide) (by decide)

theorem boundg124 : Universal (edge g124) 19 :=
  ScoreSeed.by_scores ([g124p0, g124p5, g124p1, g124p2, g124p3] : List (Rule (edge g124))).get 19 9 9 (by decide) middle23

def g120p3 : Rule (edge g120) :=
  labelled_rule g120 g124 g5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg124) (by exact @boundg5) (by decide) (by decide)

def g150 : Edges 13 := [(0,10), (0,11), (1,0), (1,2), (2,3), (4,1), (5,0), (6,5), (7,5), (8,5), (9,5), (12,0)]

noncomputable def middle26grade : Fin 13 → ℕ := ([9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle26 : PortOrder.Middle (edge g150) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g150) middle26grade 18 8 9 {0}
    [(1,0,false,0), (5,0,false,0), (12,0,false,0), (2,1,true,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (9,5,false,0), (3,2,true,0), (4,1,false,0), (10,0,true,0), (11,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g150) (edge g1) middle26grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g151 : Edges 10 := [(0,1), (1,2), (3,0), (5,4), (6,4), (7,4), (8,4)]

def g152 : Edges 5 := [(0,1), (1,2), (3,0)]

theorem boundg152 : Universal (edge g152) 5 :=
  LeafCertificates.relabel g152 g19 ([1, 0, 3, 2, 4]).get false (by decide) (by decide) (by exact @boundg19) (by decide)

theorem boundg151 : Universal (edge g151) 10 :=
  combine_pieces g151 g115 g152 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4]).get
    8 5 (by exact @boundg115) (by exact @boundg152) (by decide) (by decide)

def g150p0 : Rule (edge g150) :=
  labelled_rule g150 g151 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inr (.inl 1), .inl 9]).get
    10 2 (by exact @boundg151) (by exact @boundg34) (by decide) (by decide)

def g150p1 : Rule (edge g150) :=
  labelled_rule g150 g1 g123 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 13 (by exact @boundg1) (by exact @boundg123) (by decide) (by decide)

def g153 : Edges 8 := [(0,5), (0,6), (1,0), (1,2), (2,3), (4,1), (7,0)]

theorem boundg153 : Universal (edge g153) 10 :=
  LeafCertificates.relabel g153 PortBatch.g307 ([0, 1, 2, 3, 4, 6, 7, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg307) (by decide)

def g150p5 : Rule (edge g150) :=
  labelled_rule g150 g127 g153 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @boundg127) (by exact @boundg153) (by decide) (by decide)

def g154 : Edges 12 := [(0,10), (1,0), (1,2), (2,3), (4,1), (5,0), (6,5), (7,5), (8,5), (9,5), (11,0)]

def g155 : Edges 10 := [(0,8), (1,2), (3,0), (4,3), (5,3), (6,3), (7,3), (9,0)]

theorem boundg155 : Universal (edge g155) 11 :=
  combine_pieces g155 g141 g65 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg141) (by exact @boundg65) (by decide) (by decide)

def g154p1 : Rule (edge g154) :=
  labelled_rule g154 g1 g155 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 11 (by exact @boundg1) (by exact @boundg155) (by decide) (by decide)

def g156 : Edges 7 := [(0,5), (1,0), (1,2), (2,3), (4,1), (6,0)]

theorem boundg156 : Universal (edge g156) 8 :=
  LeafCertificates.relabel g156 g50 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg50) (by decide)

def g154p5 : Rule (edge g154) :=
  labelled_rule g154 g127 g156 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @boundg127) (by exact @boundg156) (by decide) (by decide)

def g157 : Edges 11 := [(0,9), (1,0), (1,2), (2,3), (4,0), (5,4), (6,4), (7,4), (8,4), (10,0)]

def g157p1 : Rule (edge g157) :=
  labelled_rule g157 g5 g155 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg5) (by exact @boundg155) (by decide) (by decide)

def g158 : Edges 6 := [(0,4), (1,0), (1,2), (2,3), (5,0)]

theorem boundg158 : Universal (edge g158) 7 :=
  LeafCertificates.relabel g158 g88 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg88) (by decide)

def g157p4 : Rule (edge g157) :=
  labelled_rule g157 g127 g158 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg127) (by exact @boundg158) (by decide) (by decide)

theorem boundg157 : Universal (edge g157) 15 :=
  by_window ([g157p1, g157p4] : List (Rule (edge g157))).get 15 0 7 (by decide) (by decide)

def g154p4 : Rule (edge g154) :=
  labelled_rule g154 g5 g157 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg5) (by exact @boundg157) (by decide) (by decide)

theorem boundg154 : Universal (edge g154) 16 :=
  by_window ([g154p1, g154p5, g154p4] : List (Rule (edge g154))).get 16 0 8 (by decide) (by decide)

def g150p10 : Rule (edge g150) :=
  labelled_rule g150 g154 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inr ()), .inl 10, .inl 11]).get
    16 0 (by exact @boundg154) (by exact @boundg5) (by decide) (by decide)

def g159 : Edges 12 := [(0,9), (0,10), (1,0), (1,2), (2,3), (4,0), (5,4), (6,4), (7,4), (8,4), (11,0)]

noncomputable def middle27grade : Fin 12 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle27 : PortOrder.Middle (edge g159) 17 8 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g159) middle27grade 17 8 8 {0}
    [(1,0,false,0), (4,0,false,0), (11,0,false,0), (2,1,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (8,4,false,0), (3,2,true,0), (9,0,true,0), (10,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g159) (edge g1) middle27grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g160 : Edges 9 := [(0,1), (1,2), (4,3), (5,3), (6,3), (7,3)]

theorem boundg160 : Universal (edge g160) 9 :=
  LeafCertificates.relabel g160 g145 ([2, 0, 1, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg145) (by decide)

def g159p0 : Rule (edge g159) :=
  labelled_rule g159 g160 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1), .inl 8]).get
    9 2 (by exact @boundg160) (by exact @boundg34) (by decide) (by decide)

def g159p1 : Rule (edge g159) :=
  labelled_rule g159 g5 g123 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg5) (by exact @boundg123) (by decide) (by decide)

def g161 : Edges 7 := [(0,4), (0,5), (1,0), (1,2), (2,3), (6,0)]

theorem boundg161 : Universal (edge g161) 9 :=
  LeafCertificates.relabel g161 PortBatch.g351 ([0, 1, 2, 3, 5, 6, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg351) (by decide)

def g159p4 : Rule (edge g159) :=
  labelled_rule g159 g127 g161 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 9 (by exact @boundg127) (by exact @boundg161) (by decide) (by decide)

def g159p3 : Rule (edge g159) :=
  labelled_rule g159 g147 g5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg147) (by exact @boundg5) (by decide) (by decide)

theorem boundg159 : Universal (edge g159) 17 :=
  ScoreSeed.by_scores ([g159p0, g159p1, g159p4, g159p3] : List (Rule (edge g159))).get 17 8 8 (by decide) middle27

def g150p4 : Rule (edge g150) :=
  labelled_rule g150 g5 g159 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg5) (by exact @boundg159) (by decide) (by decide)

theorem boundg150 : Universal (edge g150) 18 :=
  ScoreSeed.by_scores ([g150p0, g150p1, g150p5, g150p10, g150p4] : List (Rule (edge g150))).get 18 8 9 (by decide) middle26

def g120p4 : Rule (edge g120) :=
  labelled_rule g120 g5 g150 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg5) (by exact @boundg150) (by decide) (by decide)

def g162 : Edges 9 := [(0,6), (0,7), (1,0), (1,2), (2,3), (4,1), (5,1), (8,0)]

def g163 : Edges 6 := [(0,3), (0,4), (1,2), (5,0)]

theorem boundg163 : Universal (edge g163) 6 :=
  LeafCertificates.relabel g163 g73 ([0, 2, 3, 1, 5, 4]).get false (by decide) (by decide) (by exact @boundg73) (by decide)

def g162p1 : Rule (edge g162) :=
  labelled_rule g162 g34 g163 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @boundg34) (by exact @boundg163) (by decide) (by decide)

def g162p4 : Rule (edge g162) :=
  labelled_rule g162 g5 g153 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg5) (by exact @boundg153) (by decide) (by decide)

theorem boundg162 : Universal (edge g162) 12 :=
  by_window ([g162p1, g162p4] : List (Rule (edge g162))).get 12 0 6 (by decide) (by decide)

def g120p6 : Rule (edge g120) :=
  labelled_rule g120 g127 g162 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 12 (by exact @boundg127) (by exact @boundg162) (by decide) (by decide)

theorem boundg120 : Universal (edge g120) 21 :=
  ScoreSeed.by_scores ([g120p0, g120p1, g120p3, g120p4, g120p6] : List (Rule (edge g120))).get 21 10 11 (by decide) middle22

def g113p3 : Rule (edge g113) :=
  labelled_rule g113 g120 g5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg120) (by exact @boundg5) (by decide) (by decide)

def g164 : Edges 14 := [(0,11), (0,12), (1,0), (1,2), (2,3), (2,4), (5,1), (6,0), (7,6), (8,6), (9,6), (10,6), (13,0)]

noncomputable def middle28grade : Fin 14 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle28 : PortOrder.Middle (edge g164) 21 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g164) middle28grade 21 10 11 {0}
    [(1,0,false,0), (6,0,false,0), (13,0,false,0), (2,1,true,0), (5,1,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (10,6,false,0), (3,2,true,0), (4,2,true,0), (11,0,true,0), (12,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g164) (edge g1) middle28grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g165 : Edges 11 := [(0,1), (1,2), (1,3), (4,0), (6,5), (7,5), (8,5), (9,5)]

def g166 : Edges 6 := [(0,1), (1,2), (1,3), (4,0)]

theorem boundg166 : Universal (edge g166) 6 :=
  LeafCertificates.relabel g166 g122 ([1, 0, 3, 4, 2, 5]).get true (by decide) (by decide) (by exact @boundg122) (by decide)

theorem boundg165 : Universal (edge g165) 11 :=
  combine_pieces g165 g115 g166 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5]).get
    8 6 (by exact @boundg115) (by exact @boundg166) (by decide) (by decide)

def g164p0 : Rule (edge g164) :=
  labelled_rule g164 g165 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inr (.inl 1), .inl 10]).get
    11 2 (by exact @boundg165) (by exact @boundg34) (by decide) (by decide)

def g164p1 : Rule (edge g164) :=
  labelled_rule g164 g1 g118 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 13 (by exact @boundg1) (by exact @boundg118) (by decide) (by decide)

def g164p3 : Rule (edge g164) :=
  labelled_rule g164 g150 g5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg150) (by exact @boundg5) (by decide) (by decide)

def g167 : Edges 13 := [(0,10), (0,11), (1,0), (1,2), (2,3), (2,4), (5,0), (6,5), (7,5), (8,5), (9,5), (12,0)]

noncomputable def middle29grade : Fin 13 → ℕ := ([9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle29 : PortOrder.Middle (edge g167) 19 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g167) middle29grade 19 9 10 {0}
    [(1,0,false,0), (5,0,false,0), (12,0,false,0), (2,1,true,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (9,5,false,0), (3,2,true,0), (4,2,true,0), (10,0,true,0), (11,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g167) (edge g1) middle29grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g168 : Edges 10 := [(0,1), (1,2), (1,3), (5,4), (6,4), (7,4), (8,4)]

def g169 : Edges 5 := [(0,1), (1,2), (1,3)]

theorem boundg169 : Universal (edge g169) 5 :=
  LeafCertificates.relabel g169 g129 ([4, 0, 2, 3, 1]).get false (by decide) (by decide) (by exact @boundg129) (by decide)

theorem boundg168 : Universal (edge g168) 10 :=
  combine_pieces g168 g115 g169 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4]).get
    8 5 (by exact @boundg115) (by exact @boundg169) (by decide) (by decide)

def g167p0 : Rule (edge g167) :=
  labelled_rule g167 g168 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inr (.inl 1), .inl 9]).get
    10 2 (by exact @boundg168) (by exact @boundg34) (by decide) (by decide)

def g167p1 : Rule (edge g167) :=
  labelled_rule g167 g5 g118 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg5) (by exact @boundg118) (by decide) (by decide)

def g167p3 : Rule (edge g167) :=
  labelled_rule g167 g159 g5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg159) (by exact @boundg5) (by decide) (by decide)

def g170 : Edges 8 := [(0,5), (0,6), (1,0), (1,2), (2,3), (2,4), (7,0)]

theorem boundg170 : Universal (edge g170) 11 :=
  LeafCertificates.relabel g170 PortBatch.g349 ([0, 1, 2, 3, 4, 6, 7, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg349) (by decide)

def g167p5 : Rule (edge g167) :=
  labelled_rule g167 g127 g170 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 11 (by exact @boundg127) (by exact @boundg170) (by decide) (by decide)

theorem boundg167 : Universal (edge g167) 19 :=
  ScoreSeed.by_scores ([g167p0, g167p1, g167p3, g167p5] : List (Rule (edge g167))).get 19 9 10 (by decide) middle29

def g164p5 : Rule (edge g164) :=
  labelled_rule g164 g5 g167 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg5) (by exact @boundg167) (by decide) (by decide)

def g171 : Edges 9 := [(0,6), (0,7), (1,0), (1,2), (2,3), (2,4), (5,1), (8,0)]

theorem boundg171 : Universal (edge g171) 12 :=
  LeafCertificates.relabel g171 PortBatch.g305 ([0, 1, 2, 3, 4, 5, 7, 8, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg305) (by decide)

def g164p6 : Rule (edge g164) :=
  labelled_rule g164 g127 g171 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 12 (by exact @boundg127) (by exact @boundg171) (by decide) (by decide)

theorem boundg164 : Universal (edge g164) 21 :=
  ScoreSeed.by_scores ([g164p0, g164p1, g164p3, g164p5, g164p6] : List (Rule (edge g164))).get 21 10 11 (by decide) middle28

def g113p5 : Rule (edge g113) :=
  labelled_rule g113 g5 g164 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg5) (by exact @boundg164) (by decide) (by decide)

theorem boundg113 : Universal (edge g113) 23 :=
  ScoreSeed.by_scores ([g113p0, g113p1, g113p3, g113p5] : List (Rule (edge g113))).get 23 10 12 (by decide) middle21

def g107p3 : Rule (edge g107) :=
  labelled_rule g107 g113 g5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg113) (by exact @boundg5) (by decide) (by decide)

def g172 : Edges 15 := [(0,12), (0,13), (1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (8,7), (9,7), (10,7), (11,7), (14,0)]

noncomputable def middle30grade : Fin 15 → ℕ := ([12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle30 : PortOrder.Middle (edge g172) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g172) middle30grade 24 11 13 {0}
    [(1,0,false,0), (7,0,false,0), (14,0,false,0), (2,1,true,0), (6,1,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (12,0,true,0), (13,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g172) (edge g1) middle30grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g173 : Edges 12 := [(0,1), (1,2), (1,3), (1,4), (5,0), (7,6), (8,6), (9,6), (10,6)]

def g174 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (5,0)]

theorem boundg174 : Universal (edge g174) 8 :=
  LeafCertificates.relabel g174 PortBatch.g304 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

theorem boundg173 : Universal (edge g173) 13 :=
  combine_pieces g173 g115 g174 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6]).get
    8 8 (by exact @boundg115) (by exact @boundg174) (by decide) (by decide)

def g172p0 : Rule (edge g172) :=
  labelled_rule g172 g173 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inr (.inl 1), .inl 11]).get
    13 2 (by exact @boundg173) (by exact @boundg34) (by decide) (by decide)

def g172p1 : Rule (edge g172) :=
  labelled_rule g172 g1 g110 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 15 (by exact @boundg1) (by exact @boundg110) (by decide) (by decide)

def g172p3 : Rule (edge g172) :=
  labelled_rule g172 g164 g5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg164) (by exact @boundg5) (by decide) (by decide)

def g175 : Edges 14 := [(0,11), (0,12), (1,0), (1,2), (2,3), (2,4), (2,5), (6,0), (7,6), (8,6), (9,6), (10,6), (13,0)]

noncomputable def middle31grade : Fin 14 → ℕ := ([11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle31 : PortOrder.Middle (edge g175) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g175) middle31grade 22 10 11 {0}
    [(1,0,false,0), (6,0,false,0), (13,0,false,0), (2,1,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (10,6,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (11,0,true,0), (12,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g175) (edge g1) middle31grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g176 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (9,5)]

def g177 : Edges 6 := [(0,1), (1,2), (1,3), (1,4)]

theorem boundg177 : Universal (edge g177) 7 :=
  LeafCertificates.relabel g177 PortBatch.g373 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg373) (by decide)

theorem boundg176 : Universal (edge g176) 12 :=
  combine_pieces g176 g115 g177 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5]).get
    8 7 (by exact @boundg115) (by exact @boundg177) (by decide) (by decide)

def g175p0 : Rule (edge g175) :=
  labelled_rule g175 g176 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inr (.inl 1), .inl 10]).get
    12 2 (by exact @boundg176) (by exact @boundg34) (by decide) (by decide)

def g175p1 : Rule (edge g175) :=
  labelled_rule g175 g5 g110 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg5) (by exact @boundg110) (by decide) (by decide)

def g178 : Edges 9 := [(0,6), (0,7), (1,0), (1,2), (2,3), (2,4), (2,5), (8,0)]

theorem boundg178 : Universal (edge g178) 12 :=
  LeafCertificates.relabel g178 PortBatch.g371 ([0, 1, 2, 3, 4, 5, 7, 8, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg371) (by decide)

def g175p6 : Rule (edge g175) :=
  labelled_rule g175 g127 g178 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 12 (by exact @boundg127) (by exact @boundg178) (by decide) (by decide)

def g175p3 : Rule (edge g175) :=
  labelled_rule g175 g167 g5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg167) (by exact @boundg5) (by decide) (by decide)

theorem boundg175 : Universal (edge g175) 22 :=
  ScoreSeed.by_scores ([g175p0, g175p1, g175p6, g175p3] : List (Rule (edge g175))).get 22 10 11 (by decide) middle31

def g172p6 : Rule (edge g172) :=
  labelled_rule g172 g5 g175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg5) (by exact @boundg175) (by decide) (by decide)

def g179 : Edges 10 := [(0,7), (0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (9,0)]

theorem boundg179 : Universal (edge g179) 14 :=
  LeafCertificates.relabel g179 PortBatch.g303 ([0, 1, 2, 3, 4, 5, 6, 8, 9, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg303) (by decide)

def g172p7 : Rule (edge g172) :=
  labelled_rule g172 g127 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 14 (by exact @boundg127) (by exact @boundg179) (by decide) (by decide)

theorem boundg172 : Universal (edge g172) 24 :=
  ScoreSeed.by_scores ([g172p0, g172p1, g172p3, g172p6, g172p7] : List (Rule (edge g172))).get 24 11 13 (by decide) middle30

def g107p6 : Rule (edge g107) :=
  labelled_rule g107 g5 g172 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg5) (by exact @boundg172) (by decide) (by decide)

theorem boundg107 : Universal (edge g107) 26 :=
  ScoreSeed.by_scores ([g107p0, g107p1, g107p3, g107p6] : List (Rule (edge g107))).get 26 11 14 (by decide) middle20

def g103p3 : Rule (edge g103) :=
  labelled_rule g103 g107 g5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 0 (by exact @boundg107) (by exact @boundg5) (by decide) (by decide)

theorem fixed329254970n1 : Universal (edge g103) 32 :=
  by_window ([g103p0, g103p3] : List (Rule (edge g103))).get 32 16 0 (by decide) (by decide)

theorem short329254970n1 : Universal (LeafTransfer.Add (edge PortBatch.entry329254970.tree) 0 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry329254970.tree 0 false g103 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false (by decide) (by decide) (by decide) (by exact @fixed329254970n1) (by decide)

def g180 : Edges 18 := [(0,14), (0,15), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (7,1), (8,1), (9,0), (10,9), (11,9), (12,9), (13,9), (16,0), (17,0)]

def g181 : Edges 15 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,0), (7,0), (9,8), (10,8), (11,8), (12,8)]

def g182 : Edges 7 := [(1,0), (2,0), (3,0), (4,0)]

theorem boundg182 : Universal (edge g182) 8 :=
  LeafCertificates.relabel g182 PortBatch.g802 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg802) (by decide)

theorem boundg181 : Universal (edge g181) 16 :=
  combine_pieces g181 g105 g182 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 8 (by exact @boundg105) (by exact @boundg182) (by decide) (by decide)

def g180p0 : Rule (edge g180) :=
  labelled_rule g180 g181 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 0), .inr (.inl 1), .inl 13, .inl 14]).get
    16 2 (by exact @boundg181) (by exact @boundg34) (by decide) (by decide)

def g183 : Edges 15 := [(0,11), (0,12), (1,2), (1,3), (1,4), (1,5), (6,0), (7,6), (8,6), (9,6), (10,6), (13,0), (14,0)]

def g184 : Edges 10 := [(0,6), (0,7), (1,0), (2,1), (3,1), (4,1), (5,1), (8,0), (9,0)]

def g185 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

def g184p0 : Rule (edge g184) :=
  labelled_rule g184 g182 g34 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inl 5, .inl 6]).get
    8 2 (by exact @boundg182) (by exact @boundg34) (by decide) (by decide)

def g186 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

theorem boundg186 : Universal (edge g186) 7 :=
  LeafCertificates.relabel g186 PortBatch.g90 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

def g184p1 : Rule (edge g184) :=
  labelled_rule g184 g127 g186 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 7 (by exact @boundg127) (by exact @boundg186) (by decide) (by decide)

theorem boundg184 : Universal (edge g184) 15 :=
  by_window ([g184p0, g184p1] : List (Rule (edge g184))).get 15 4 2 (by decide) (by decide)

theorem boundg185 : Universal (edge g185) 8 :=
  LeafCertificates.relabel g185 g115 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg115) (by decide)

theorem boundg183 : Universal (edge g183) 18 :=
  combine_pieces g183 g184 g185 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 8 (by exact @boundg184) (by exact @boundg185) (by decide) (by decide)

def g180p1 : Rule (edge g180) :=
  labelled_rule g180 g34 g183 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    2 18 (by exact @boundg34) (by exact @boundg183) (by decide) (by decide)

theorem fixed329254970n2 : Universal (edge g180) 34 :=
  by_window ([g180p0, g180p1] : List (Rule (edge g180))).get 34 2 2 (by decide) (by decide)

theorem short329254970n2 : Universal (LeafTransfer.Add (edge PortBatch.entry329254970.tree) 0 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry329254970.tree 0 false g180 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false (by decide) (by decide) (by decide) (by exact @fixed329254970n2) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.AllSeventy
