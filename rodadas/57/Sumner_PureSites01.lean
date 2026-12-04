import Sumner_LeafCertificates

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 15 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (7,1), (7,8), (7,9), (10,11), (12,11), (12,13), (14,11)]

def g1 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (7,1), (7,8), (7,9)]

def g2 : Edges 5 := [(0,1), (2,1), (2,3), (4,1)]

def g3 : Edges 0 := []

def g4 : Edges 9 := [(0,1), (6,1), (6,7), (6,8)]

theorem boundg3 : Universal (edge g3) 0 :=
  LeafCertificates.relabel g3 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g5 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

def g6 : Edges 4 := []

theorem boundg5 : Universal (edge g5) 8 :=
  LeafCertificates.relabel g5 PortBatch.g33 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

theorem boundg6 : Universal (edge g6) 4 :=
  LeafCertificates.relabel g6 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg4 : Universal (edge g4) 9 :=
  combine_pieces g4 g5 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4]).get
    8 4 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g1p2 : Rule (edge g1) :=
  labelled_rule g1 g3 g4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 18 :=
  by_window ([g1p2] : List (Rule (edge g1))).get 18 0 9 (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 8 :=
  LeafCertificates.relabel g2 g5 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @boundg5) (by decide)

theorem boundg0 : Universal (edge g0) 18 :=
  combine_pieces g0 g1 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 8 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

noncomputable def site013945478v0 : LeafCertificates.Entry :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,0,true,1,LeafCertificates.tail PortBatch.entry013945478.tree 0 true g0 18 1
    (by exact @PortBatch.case013945478) (by exact @boundg0) (by decide) {0,1,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g7 : Edges 15 := [(2,1), (2,3), (2,4), (2,5), (2,6), (7,1), (7,8), (7,9), (10,0), (10,11), (12,11), (12,13), (14,11)]

def g8 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,0), (6,7), (6,8)]

def g9 : Edges 6 := [(1,0), (1,2), (3,2), (3,4), (5,2)]

def g10 : Edges 8 := [(5,0), (5,6), (5,7)]

def g11 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg11 : Universal (edge g11) 6 :=
  LeafCertificates.relabel g11 PortPilot.g40 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg10 : Universal (edge g10) 8 :=
  combine_pieces g10 g11 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg11) (by exact @boundg6) (by decide) (by decide)

def g8p1 : Rule (edge g8) :=
  labelled_rule g8 g3 g10 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg10) (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 16 :=
  by_window ([g8p1] : List (Rule (edge g8))).get 16 0 8 (by decide) (by decide)

def g12 : Edges 5 := [(2,1), (2,3), (4,1)]

def g13 : Edges 1 := []

def g14 : Edges 4 := [(1,0), (1,2), (3,0)]

theorem boundg13 : Universal (edge g13) 1 :=
  LeafCertificates.relabel g13 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

theorem boundg14 : Universal (edge g14) 4 :=
  LeafCertificates.relabel g14 PortBatch.g8 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem boundg12 : Universal (edge g12) 5 :=
  combine_pieces g12 g13 g14 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3]).get
    1 4 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

def g9p1 : Rule (edge g9) :=
  labelled_rule g9 g3 g12 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg12) (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 10 :=
  by_window ([g9p1] : List (Rule (edge g9))).get 10 0 5 (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 19 :=
  combine_pieces g7 g8 g9 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 10 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

noncomputable def site013945478v1 : LeafCertificates.Entry :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,1,false,2,LeafCertificates.tail PortBatch.entry013945478.tree 1 false g7 19 2
    (by exact @PortBatch.case013945478) (by exact @boundg7) (by decide) {1,0,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g15 : Edges 15 := [(1,0), (2,3), (2,4), (2,5), (2,6), (7,8), (7,9), (10,0), (10,11), (12,11), (12,13), (14,11)]

def g16 : Edges 7 := [(1,0), (2,0), (2,3), (4,3), (4,5), (6,3)]

def g17 : Edges 8 := [(0,1), (0,2), (0,3), (0,4), (5,6), (5,7)]

theorem boundg16 : Universal (edge g16) 12 :=
  LeafCertificates.relabel g16 PortBatch.g4 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg4) (by decide)

theorem boundg17 : Universal (edge g17) 9 :=
  LeafCertificates.relabel g17 PortBatch.g704 ([1, 0, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg704) (by decide)

theorem boundg15 : Universal (edge g15) 16 :=
  combine_pieces g15 g16 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 9 (by exact @boundg16) (by exact @boundg17) (by decide) (by decide)

noncomputable def site013945478v2 : LeafCertificates.Entry :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,2,true,0,LeafCertificates.tail PortBatch.entry013945478.tree 2 true g15 16 0
    (by exact @PortBatch.case013945478) (by exact @boundg15) (by decide) {2,1,3,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g18 : Edges 15 := [(1,0), (1,2), (7,2), (7,8), (7,9), (10,0), (10,11), (12,11), (12,13), (14,11)]

def g19 : Edges 11 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7)]

def g20 : Edges 10 := [(1,0), (1,2), (3,2), (3,4), (3,5), (7,6), (7,8), (9,6)]

def g21 : Edges 6 := [(1,0), (1,2), (3,2), (3,4), (3,5)]

def g22 : Edges 5 := [(1,0), (1,2)]

def g23 : Edges 3 := [(1,0), (1,2)]

def g24 : Edges 2 := []

theorem boundg23 : Universal (edge g23) 4 :=
  LeafCertificates.relabel g23 PortPilot.g36 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg24 : Universal (edge g24) 2 :=
  LeafCertificates.relabel g24 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg22 : Universal (edge g22) 5 :=
  combine_pieces g22 g23 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1]).get
    4 2 (by exact @boundg23) (by exact @boundg24) (by decide) (by decide)

def g21p3 : Rule (edge g21) :=
  labelled_rule g21 g3 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg22) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 10 :=
  by_window ([g21p3] : List (Rule (edge g21))).get 10 0 5 (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 10 :=
  combine_pieces g20 g21 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @boundg21) (by exact @boundg14) (by decide) (by decide)

def g19p6 : Rule (edge g19) :=
  labelled_rule g19 g3 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg20) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 20 :=
  by_window ([g19p6] : List (Rule (edge g19))).get 20 0 10 (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 20 :=
  combine_pieces g18 g19 g6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 4 (by exact @boundg19) (by exact @boundg6) (by decide) (by decide)

noncomputable def site013945478v3 : LeafCertificates.Entry :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,3,false,0,LeafCertificates.tail PortBatch.entry013945478.tree 3 false g18 20 0
    (by exact @PortBatch.case013945478) (by exact @boundg18) (by decide) {3,2,4,5,6,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g25 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (10,0), (10,11), (12,11), (12,13), (14,11)]

def g26 : Edges 3 := []

def g27 : Edges 10 := [(1,0), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8), (9,6)]

theorem boundg26 : Universal (edge g26) 3 :=
  LeafCertificates.relabel g26 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg27 : Universal (edge g27) 12 :=
  LeafCertificates.relabel g27 PortBatch.g3 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg3) (by decide)

noncomputable def a0roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g25) :=
  PortOrder.labelled g25 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g3 g26 g27 g3) (PortOrder.four_bounds g3 g26 g27 g3 (by exact @boundg3) (by exact @boundg26) (by exact @boundg27) (by exact @boundg3))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g25.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g26 g27 g3) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g25))).get ([a0] : List (PortOrder.Rule (edge g25))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site013945478v4 : LeafCertificates.Entry :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,4,true,12,LeafCertificates.tail PortBatch.entry013945478.tree 4 true g25 28 12
    (by exact @PortBatch.case013945478) (by exact @boundg25) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site013945478v5 : LeafCertificates.Entry :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,5,true,12,LeafCertificates.tail PortBatch.entry013945478.tree 5 true g25 28 12
    (by exact @PortBatch.case013945478) (by exact @boundg25) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site013945478v6 : LeafCertificates.Entry :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,6,true,12,LeafCertificates.tail PortBatch.entry013945478.tree 6 true g25 28 12
    (by exact @PortBatch.case013945478) (by exact @boundg25) (by decide) {6,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site013945478v7 : LeafCertificates.Entry :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,7,true,12,LeafCertificates.tail PortBatch.entry013945478.tree 7 true g25 28 12
    (by exact @PortBatch.case013945478) (by exact @boundg25) (by decide) {7,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g28 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (10,0), (10,11), (12,11), (12,13), (14,11)]

def g29 : Edges 13 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,0), (8,9), (10,9), (10,11), (12,9)]

noncomputable def middle0grade : Fin 13 → ℕ := ([0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g29) 24 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g29) middle0grade 24 9 13 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,false,0), (0,1,true,0), (8,0,false,0), (9,8,true,0), (10,9,false,0), (11,10,true,0), (12,9,false,0), (6,3,true,0), (7,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g29) (edge g13) middle0grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g30 : Edges 12 := [(1,0), (1,2), (7,0), (7,8), (9,8), (9,10), (11,8)]

def g31 : Edges 8 := [(1,0), (1,2), (3,0), (3,4), (5,4), (5,6), (7,4)]

def g32 : Edges 7 := [(1,0), (1,2), (4,3), (4,5), (6,3)]

theorem boundg32 : Universal (edge g32) 7 :=
  combine_pieces g32 g23 g14 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3]).get
    4 4 (by exact @boundg23) (by exact @boundg14) (by decide) (by decide)

def g31p3 : Rule (edge g31) :=
  labelled_rule g31 g3 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg32) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 14 :=
  by_window ([g31p3] : List (Rule (edge g31))).get 14 0 7 (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 14 :=
  combine_pieces g30 g31 g6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 4 (by exact @boundg31) (by exact @boundg6) (by decide) (by decide)

def g29p3 : Rule (edge g29) :=
  labelled_rule g29 g3 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg3) (by exact @boundg30) (by decide) (by decide)

def g33 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (7,8), (9,8), (9,10), (11,8)]

def g34 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6)]

def g35 : Edges 6 := [(0,1)]

theorem boundg35 : Universal (edge g35) 6 :=
  LeafCertificates.relabel g35 PortBatch.g508 ([5, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg508) (by decide)

def g34p2 : Rule (edge g34) :=
  labelled_rule g34 g3 g35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg35) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 12 :=
  by_window ([g34p2] : List (Rule (edge g34))).get 12 0 6 (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 15 :=
  combine_pieces g33 g34 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    12 8 (by exact @boundg34) (by exact @boundg2) (by decide) (by decide)

def g29p0 : Rule (edge g29) :=
  labelled_rule g29 g33 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 0 (by exact @boundg33) (by exact @boundg3) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 24 :=
  ScoreSeed.by_scores ([g29p3, g29p0] : List (Rule (edge g29))).get 24 9 13 (by decide) middle0

theorem boundg28 : Universal (edge g28) 24 :=
  combine_pieces g28 g29 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg29) (by exact @boundg24) (by decide) (by decide)

noncomputable def site013945478v8 : LeafCertificates.Entry :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,8,false,6,LeafCertificates.tail PortBatch.entry013945478.tree 8 false g28 24 6
    (by exact @PortBatch.case013945478) (by exact @boundg28) (by decide) {8,2,9,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g36 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (10,0), (10,11), (12,11), (12,13), (14,11)]

def g37 : Edges 9 := [(1,0), (2,3), (4,0), (4,5), (6,5), (6,7), (8,5)]

def g38 : Edges 2 := [(0,1)]

theorem boundg38 : Universal (edge g38) 2 :=
  LeafCertificates.relabel g38 PortPilot.g5 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

theorem boundg37 : Universal (edge g37) 12 :=
  combine_pieces g37 g16 g38 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 2 (by exact @boundg16) (by exact @boundg38) (by decide) (by decide)

noncomputable def a1roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 9 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 9)⟩, .inr ⟨(true,false),(1 : Fin 9)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 9)⟩, .inr ⟨(true,false),(3 : Fin 9)⟩, .inr ⟨(true,false),(4 : Fin 9)⟩, .inr ⟨(true,false),(5 : Fin 9)⟩, .inr ⟨(true,false),(6 : Fin 9)⟩, .inr ⟨(true,false),(7 : Fin 9)⟩, .inr ⟨(true,false),(8 : Fin 9)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g36) :=
  PortOrder.labelled g36 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g3 g6 g37 g3) (PortOrder.four_bounds g3 g6 g37 g3 (by exact @boundg3) (by exact @boundg6) (by exact @boundg37) (by exact @boundg3))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g36.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g6 g37 g3) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g36))).get ([a1] : List (PortOrder.Rule (edge g36))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site013945478v9 : LeafCertificates.Entry :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,9,true,12,LeafCertificates.tail PortBatch.entry013945478.tree 9 true g36 28 12
    (by exact @PortBatch.case013945478) (by exact @boundg36) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site013945478v10 : LeafCertificates.Entry :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,10,true,12,LeafCertificates.tail PortBatch.entry013945478.tree 10 true g36 28 12
    (by exact @PortBatch.case013945478) (by exact @boundg36) (by decide) {10,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g39 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (12,11), (12,13), (14,11)]

def g40 : Edges 11 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10)]

def g41 : Edges 10 := [(1,0), (1,2), (7,2), (7,8), (7,9)]

theorem boundg41 : Universal (edge g41) 10 :=
  combine_pieces g41 g21 g6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @boundg21) (by exact @boundg6) (by decide) (by decide)

def g40p3 : Rule (edge g40) :=
  labelled_rule g40 g3 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg41) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 20 :=
  by_window ([g40p3] : List (Rule (edge g40))).get 20 0 10 (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 20 :=
  combine_pieces g39 g40 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    20 4 (by exact @boundg40) (by exact @boundg14) (by decide) (by decide)

noncomputable def site013945478v11 : LeafCertificates.Entry :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,11,false,3,LeafCertificates.tail PortBatch.entry013945478.tree 11 false g39 20 3
    (by exact @PortBatch.case013945478) (by exact @boundg39) (by decide) {11,0,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g42 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (12,13)]

def g43 : Edges 12 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0)]

def g44 : Edges 3 := [(0,1)]

def g45 : Edges 2 := [(1,0)]

theorem boundg45 : Universal (edge g45) 2 :=
  LeafCertificates.relabel g45 g38 ([1, 0]).get false (by decide) (by decide) (by exact @boundg38) (by decide)

noncomputable def a2roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 8 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 2)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g43) :=
  PortOrder.labelled g43 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 9 0) (PortOrder.four 0 10 9 0)
    (PortOrder.forests g3 g45 g17 g3) (PortOrder.four_bounds g3 g45 g17 g3 (by exact @boundg3) (by exact @boundg45) (by exact @boundg17) (by exact @boundg3))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g43.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g45 g17 g3) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g43))).get ([a2] : List (PortOrder.Rule (edge g43))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 3 :=
  LeafCertificates.relabel g44 PortBatch.g117 ([0, 2, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

theorem boundg42 : Universal (edge g42) 22 :=
  combine_pieces g42 g43 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    22 3 (by exact @boundg43) (by exact @boundg44) (by decide) (by decide)

noncomputable def site013945478v12 : LeafCertificates.Entry :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,12,true,4,LeafCertificates.tail PortBatch.entry013945478.tree 12 true g42 22 4
    (by exact @PortBatch.case013945478) (by exact @boundg42) (by decide) {12,11,13,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g46 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (11,12), (14,12)]

def g47 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (11,12), (13,12)]

def g48 : Edges 4 := [(1,0), (1,2), (3,2)]

theorem boundg48 : Universal (edge g48) 4 :=
  LeafCertificates.relabel g48 g14 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @boundg14) (by decide)

noncomputable def a3roles : Fin 14 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 8 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 4)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g47) :=
  PortOrder.labelled g47 (PortOrder.four 0 4 8 0) (PortOrder.four 0 4 9 0) (PortOrder.four 0 12 9 0)
    (PortOrder.forests g3 g48 g17 g3) (PortOrder.four_bounds g3 g48 g17 g3 (by exact @boundg3) (by exact @boundg48) (by exact @boundg17) (by exact @boundg3))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g47.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g48 g17 g3) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g47))).get ([a3] : List (PortOrder.Rule (edge g47))).get 26 13 (by decide) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 26 :=
  combine_pieces g46 g47 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inl 13]).get
    26 1 (by exact @boundg47) (by exact @boundg13) (by decide) (by decide)

noncomputable def site013945478v13 : LeafCertificates.Entry :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,13,false,9,LeafCertificates.tail PortBatch.entry013945478.tree 13 false g46 26 9
    (by exact @PortBatch.case013945478) (by exact @boundg46) (by decide) {13,12,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g49 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (11,12), (13,12), (14,12)]

def g50 : Edges 9 := [(1,0), (2,3), (2,4), (5,0), (5,6), (7,6), (8,6)]

def g51 : Edges 6 := [(1,0), (2,0), (2,3), (4,3), (5,3)]

def g52 : Edges 3 := [(0,1), (0,2)]

theorem boundg51 : Universal (edge g51) 10 :=
  LeafCertificates.relabel g51 g21 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg21) (by decide)

theorem boundg52 : Universal (edge g52) 4 :=
  LeafCertificates.relabel g52 g23 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg23) (by decide)

theorem boundg50 : Universal (edge g50) 10 :=
  combine_pieces g50 g51 g52 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @boundg51) (by exact @boundg52) (by decide) (by decide)

noncomputable def a4roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 9 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 9)⟩, .inr ⟨(true,false),(1 : Fin 9)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 9)⟩, .inr ⟨(true,false),(3 : Fin 9)⟩, .inr ⟨(true,false),(4 : Fin 9)⟩, .inr ⟨(true,false),(5 : Fin 9)⟩, .inr ⟨(true,false),(6 : Fin 9)⟩, .inr ⟨(true,false),(7 : Fin 9)⟩, .inr ⟨(true,false),(8 : Fin 9)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g49) :=
  PortOrder.labelled g49 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 10 0) (PortOrder.four 0 13 10 0)
    (PortOrder.forests g3 g6 g50 g3) (PortOrder.four_bounds g3 g6 g50 g3 (by exact @boundg3) (by exact @boundg6) (by exact @boundg50) (by exact @boundg3))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g49.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g6 g50 g3) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g49))).get ([a4] : List (PortOrder.Rule (edge g49))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site013945478v14 : LeafCertificates.Entry :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,14,true,12,LeafCertificates.tail PortBatch.entry013945478.tree 14 true g49 28 12
    (by exact @PortBatch.case013945478) (by exact @boundg49) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g53 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (11,12), (13,12), (13,14)]

def g54 : Edges 9 := [(1,0), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8)]

def g55 : Edges 6 := [(1,0), (2,0), (2,3), (4,3), (4,5)]

def g56 : Edges 5 := [(1,0), (3,2), (3,4)]

theorem boundg56 : Universal (edge g56) 5 :=
  LeafCertificates.relabel g56 PortPilot.g35 ([0, 4, 2, 1, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg35) (by decide)

def g55p2 : Rule (edge g55) :=
  labelled_rule g55 g3 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg56) (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 10 :=
  by_window ([g55p2] : List (Rule (edge g55))).get 10 0 5 (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 10 :=
  combine_pieces g54 g55 g52 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @boundg55) (by exact @boundg52) (by decide) (by decide)

noncomputable def a5roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 9 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 9)⟩, .inr ⟨(true,false),(1 : Fin 9)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 9)⟩, .inr ⟨(true,false),(3 : Fin 9)⟩, .inr ⟨(true,false),(4 : Fin 9)⟩, .inr ⟨(true,false),(5 : Fin 9)⟩, .inr ⟨(true,false),(6 : Fin 9)⟩, .inr ⟨(true,false),(7 : Fin 9)⟩, .inr ⟨(true,false),(8 : Fin 9)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g53) :=
  PortOrder.labelled g53 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 10 0) (PortOrder.four 0 13 10 0)
    (PortOrder.forests g3 g6 g54 g3) (PortOrder.four_bounds g3 g6 g54 g3 (by exact @boundg3) (by exact @boundg6) (by exact @boundg54) (by exact @boundg3))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g53.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g6 g54 g3) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g53))).get ([a5] : List (PortOrder.Rule (edge g53))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site013945478v15 : LeafCertificates.Entry :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,15,false,12,LeafCertificates.tail PortBatch.entry013945478.tree 15 false g53 28 12
    (by exact @PortBatch.case013945478) (by exact @boundg53) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g57 : Edges 15 := [(1,0), (1,2), (1,7), (3,2), (4,2), (5,2), (6,2), (8,7), (9,7), (11,10), (11,12), (11,13), (14,10)]

theorem boundg57 : Universal (edge g57) 18 :=
  LeafCertificates.relabel g57 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 11, 10, 14, 13]).get true (by decide) (by decide) (by exact @boundg0) (by decide)

noncomputable def site013956359v0 : LeafCertificates.Entry :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,0,false,1,LeafCertificates.tail PortBatch.entry013956359.tree 0 false g57 18 1
    (by exact @PortBatch.case013956359) (by exact @boundg57) (by decide) {0,1,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g58 : Edges 15 := [(0,10), (1,2), (1,7), (3,2), (4,2), (5,2), (6,2), (8,7), (9,7), (11,10), (11,12), (11,13), (14,10)]

def g59 : Edges 9 := [(0,1), (0,6), (2,1), (3,1), (4,1), (5,1), (7,6), (8,6)]

def g60 : Edges 6 := [(0,1), (2,1), (2,3), (2,4), (5,1)]

theorem boundg59 : Universal (edge g59) 16 :=
  LeafCertificates.relabel g59 g8 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg8) (by decide)

def g61 : Edges 5 := [(0,1), (4,1)]

theorem boundg61 : Universal (edge g61) 5 :=
  LeafCertificates.relabel g61 g22 ([0, 1, 3, 4, 2]).get true (by decide) (by decide) (by exact @boundg22) (by decide)

def g60p2 : Rule (edge g60) :=
  labelled_rule g60 g3 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg61) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 10 :=
  by_window ([g60p2] : List (Rule (edge g60))).get 10 0 5 (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 19 :=
  combine_pieces g58 g59 g60 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 10 (by exact @boundg59) (by exact @boundg60) (by decide) (by decide)

noncomputable def site013956359v1 : LeafCertificates.Entry :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,1,true,2,LeafCertificates.tail PortBatch.entry013956359.tree 1 true g58 19 2
    (by exact @PortBatch.case013956359) (by exact @boundg58) (by decide) {1,0,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g62 : Edges 15 := [(0,1), (0,10), (3,2), (4,2), (5,2), (6,2), (8,7), (9,7), (11,10), (11,12), (11,13), (14,10)]

def g63 : Edges 7 := [(0,1), (0,2), (3,2), (3,4), (3,5), (6,2)]

def g64 : Edges 8 := [(1,0), (2,0), (3,0), (4,0), (6,5), (7,5)]

theorem boundg63 : Universal (edge g63) 12 :=
  LeafCertificates.relabel g63 PortBatch.g13 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg13) (by decide)

theorem boundg64 : Universal (edge g64) 9 :=
  LeafCertificates.relabel g64 g17 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg17) (by decide)

theorem boundg62 : Universal (edge g62) 16 :=
  combine_pieces g62 g63 g64 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 9 (by exact @boundg63) (by exact @boundg64) (by decide) (by decide)

noncomputable def site013956359v2 : LeafCertificates.Entry :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,2,false,0,LeafCertificates.tail PortBatch.entry013956359.tree 2 false g62 16 0
    (by exact @PortBatch.case013956359) (by exact @boundg62) (by decide) {2,1,3,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g65 : Edges 15 := [(0,1), (0,10), (2,1), (2,7), (8,7), (9,7), (11,10), (11,12), (11,13), (14,10)]

def g66 : Edges 11 := [(0,1), (0,6), (2,1), (2,3), (4,3), (5,3), (7,6), (7,8), (7,9), (10,6)]

def g67 : Edges 10 := [(0,1), (2,1), (2,3), (4,3), (5,3), (6,7), (6,8)]

def g68 : Edges 6 := [(0,1), (2,1), (2,3), (4,3), (5,3)]

def g69 : Edges 4 := [(0,1), (0,2)]

theorem boundg68 : Universal (edge g68) 10 :=
  LeafCertificates.relabel g68 g51 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg51) (by decide)

theorem boundg69 : Universal (edge g69) 4 :=
  LeafCertificates.relabel g69 PortBatch.g550 ([1, 2, 3, 0]).get true (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

theorem boundg67 : Universal (edge g67) 10 :=
  combine_pieces g67 g68 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @boundg68) (by exact @boundg69) (by decide) (by decide)

def g66p6 : Rule (edge g66) :=
  labelled_rule g66 g67 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg67) (by exact @boundg3) (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 20 :=
  by_window ([g66p6] : List (Rule (edge g66))).get 20 10 0 (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 20 :=
  combine_pieces g65 g66 g6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 4 (by exact @boundg66) (by exact @boundg6) (by decide) (by decide)

noncomputable def site013956359v3 : LeafCertificates.Entry :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,3,true,0,LeafCertificates.tail PortBatch.entry013956359.tree 3 true g65 20 0
    (by exact @PortBatch.case013956359) (by exact @boundg65) (by decide) {3,2,4,5,6,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g70 : Edges 15 := [(0,1), (0,10), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (8,7), (9,7), (11,10), (11,12), (11,13), (14,10)]

def g71 : Edges 10 := [(0,1), (0,5), (3,2), (4,2), (6,5), (6,7), (6,8), (9,5)]

theorem boundg71 : Universal (edge g71) 12 :=
  LeafCertificates.relabel g71 PortBatch.g12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg12) (by decide)

noncomputable def a6roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 10 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 10)⟩, .inr ⟨(false,true),(1 : Fin 10)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 10)⟩, .inr ⟨(false,true),(5 : Fin 10)⟩, .inr ⟨(false,true),(6 : Fin 10)⟩, .inr ⟨(false,true),(7 : Fin 10)⟩, .inr ⟨(false,true),(8 : Fin 10)⟩, .inr ⟨(false,true),(9 : Fin 10)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g70) :=
  PortOrder.labelled g70 (PortOrder.four 0 10 3 0) (PortOrder.four 0 12 3 0) (PortOrder.four 0 12 13 0)
    (PortOrder.forests g3 g71 g26 g3) (PortOrder.four_bounds g3 g71 g26 g3 (by exact @boundg3) (by exact @boundg71) (by exact @boundg26) (by exact @boundg3))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g70.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g71 g26 g3) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg70 : Universal (edge g70) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g70))).get ([a6] : List (PortOrder.Rule (edge g70))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site013956359v4 : LeafCertificates.Entry :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,4,false,12,LeafCertificates.tail PortBatch.entry013956359.tree 4 false g70 28 12
    (by exact @PortBatch.case013956359) (by exact @boundg70) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site013956359v5 : LeafCertificates.Entry :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,5,false,12,LeafCertificates.tail PortBatch.entry013956359.tree 5 false g70 28 12
    (by exact @PortBatch.case013956359) (by exact @boundg70) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site013956359v6 : LeafCertificates.Entry :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,6,false,12,LeafCertificates.tail PortBatch.entry013956359.tree 6 false g70 28 12
    (by exact @PortBatch.case013956359) (by exact @boundg70) (by decide) {6,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site013956359v7 : LeafCertificates.Entry :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,7,false,12,LeafCertificates.tail PortBatch.entry013956359.tree 7 false g70 28 12
    (by exact @PortBatch.case013956359) (by exact @boundg70) (by decide) {7,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g72 : Edges 15 := [(0,1), (0,10), (2,1), (2,3), (4,3), (5,3), (6,3), (7,3), (11,10), (11,12), (11,13), (14,10)]

def g73 : Edges 13 := [(0,1), (0,8), (2,1), (2,3), (4,3), (5,3), (6,3), (7,3), (9,8), (9,10), (9,11), (12,8)]

def g74 : Edges 13 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,0), (8,9), (8,12), (10,9), (11,9)]

noncomputable def middle1grade : Fin 13 → ℕ := ([0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g74) 24 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g74) middle1grade 24 9 13 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,false,0), (0,1,true,0), (8,0,false,0), (9,8,true,0), (12,8,true,0), (10,9,false,0), (11,9,false,0), (6,3,true,0), (7,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g74) (edge g13) middle1grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g75 : Edges 12 := [(0,1), (0,7), (2,1), (8,7), (8,9), (8,10), (11,7)]

def g76 : Edges 8 := [(0,1), (0,3), (2,1), (4,3), (4,5), (4,6), (7,3)]

def g77 : Edges 7 := [(0,1), (2,1), (3,4), (3,5)]

def g78 : Edges 3 := [(0,1), (2,1)]

theorem boundg78 : Universal (edge g78) 4 :=
  LeafCertificates.relabel g78 g52 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg52) (by decide)

theorem boundg77 : Universal (edge g77) 7 :=
  combine_pieces g77 g78 g69 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3]).get
    4 4 (by exact @boundg78) (by exact @boundg69) (by decide) (by decide)

def g76p3 : Rule (edge g76) :=
  labelled_rule g76 g77 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg77) (by exact @boundg3) (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 14 :=
  by_window ([g76p3] : List (Rule (edge g76))).get 14 7 0 (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 14 :=
  combine_pieces g75 g76 g6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 4 (by exact @boundg76) (by exact @boundg6) (by decide) (by decide)

def g73p3 : Rule (edge g73) :=
  labelled_rule g73 g75 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg75) (by exact @boundg3) (by decide) (by decide)

def g79 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (8,7), (8,9), (8,10), (11,7)]

theorem boundg79 : Universal (edge g79) 15 :=
  LeafCertificates.relabel g79 g33 ([0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 11, 10]).get true (by decide) (by decide) (by exact @boundg33) (by decide)

def g73p0 : Rule (edge g73) :=
  labelled_rule g73 g3 g79 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @boundg3) (by exact @boundg79) (by decide) (by decide)

theorem boundg73 : Universal (edge g73) 24 :=
  ScoreSeed.by_scores ([g73p3, g73p0] : List (Rule (edge g73))).get 24 10 14 (by decide) (PortOrder.turn_middle (D:=edge g73) (E:=edge g74) (by decide) middle1 (by decide))

theorem boundg72 : Universal (edge g72) 24 :=
  combine_pieces g72 g73 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg73) (by exact @boundg24) (by decide) (by decide)

noncomputable def site013956359v8 : LeafCertificates.Entry :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,8,true,6,LeafCertificates.tail PortBatch.entry013956359.tree 8 true g72 24 6
    (by exact @PortBatch.case013956359) (by exact @boundg72) (by decide) {8,2,9,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g80 : Edges 15 := [(0,1), (0,10), (2,1), (2,3), (2,8), (4,3), (5,3), (6,3), (7,3), (9,8), (11,10), (11,12), (11,13), (14,10)]

def g81 : Edges 9 := [(0,1), (0,4), (3,2), (5,4), (5,6), (5,7), (8,4)]

theorem boundg81 : Universal (edge g81) 12 :=
  combine_pieces g81 g63 g45 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 2 (by exact @boundg63) (by exact @boundg45) (by decide) (by decide)

noncomputable def a7roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 9 4 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 9)⟩, .inr ⟨(false,true),(1 : Fin 9)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 9)⟩, .inr ⟨(false,true),(3 : Fin 9)⟩, .inr ⟨(false,true),(4 : Fin 9)⟩, .inr ⟨(false,true),(5 : Fin 9)⟩, .inr ⟨(false,true),(6 : Fin 9)⟩, .inr ⟨(false,true),(7 : Fin 9)⟩, .inr ⟨(false,true),(8 : Fin 9)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g80) :=
  PortOrder.labelled g80 (PortOrder.four 0 9 4 0) (PortOrder.four 0 12 4 0) (PortOrder.four 0 12 13 0)
    (PortOrder.forests g3 g81 g6 g3) (PortOrder.four_bounds g3 g81 g6 g3 (by exact @boundg3) (by exact @boundg81) (by exact @boundg6) (by exact @boundg3))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g80.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g81 g6 g3) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g80))).get ([a7] : List (PortOrder.Rule (edge g80))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site013956359v9 : LeafCertificates.Entry :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,9,false,12,LeafCertificates.tail PortBatch.entry013956359.tree 9 false g80 28 12
    (by exact @PortBatch.case013956359) (by exact @boundg80) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site013956359v10 : LeafCertificates.Entry :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,10,false,12,LeafCertificates.tail PortBatch.entry013956359.tree 10 false g80 28 12
    (by exact @PortBatch.case013956359) (by exact @boundg80) (by decide) {10,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g82 : Edges 15 := [(0,1), (2,1), (2,3), (2,8), (4,3), (5,3), (6,3), (7,3), (9,8), (10,8), (11,12), (11,13)]

def g83 : Edges 11 := [(0,1), (2,1), (2,3), (2,8), (4,3), (5,3), (6,3), (7,3), (9,8), (10,8)]

theorem boundg83 : Universal (edge g83) 20 :=
  LeafCertificates.relabel g83 g40 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg40) (by decide)

theorem boundg82 : Universal (edge g82) 20 :=
  combine_pieces g82 g83 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    20 4 (by exact @boundg83) (by exact @boundg69) (by decide) (by decide)

noncomputable def site013956359v11 : LeafCertificates.Entry :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,11,true,2,LeafCertificates.tail PortBatch.entry013956359.tree 11 true g82 20 2
    (by exact @PortBatch.case013956359) (by exact @boundg82) (by decide) {11,0,12,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g84 : Edges 15 := [(0,1), (0,11), (2,1), (2,3), (2,8), (4,3), (5,3), (6,3), (7,3), (9,8), (10,8), (14,11)]

def g85 : Edges 13 := [(0,1), (0,11), (2,1), (2,3), (2,8), (4,3), (5,3), (6,3), (7,3), (9,8), (10,8), (12,11)]

def g86 : Edges 12 := [(0,1), (0,10), (3,2), (4,2), (5,2), (6,2), (8,7), (9,7), (11,10)]

def g87 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g88 : Edges 7 := [(0,1), (0,5), (3,2), (4,2), (6,5)]

theorem boundg87 : Universal (edge g87) 8 :=
  LeafCertificates.relabel g87 PortBatch.g84 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg88 : Universal (edge g88) 7 :=
  LeafCertificates.relabel g88 g32 ([3, 6, 1, 0, 2, 4, 5]).get true (by decide) (by decide) (by exact @boundg32) (by decide)

theorem boundg86 : Universal (edge g86) 12 :=
  combine_pieces g86 g87 g88 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 7 (by exact @boundg87) (by exact @boundg88) (by decide) (by decide)

def g85p2 : Rule (edge g85) :=
  labelled_rule g85 g3 g86 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg86) (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 24 :=
  by_window ([g85p2] : List (Rule (edge g85))).get 24 0 12 (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 24 :=
  combine_pieces g84 g85 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inl 12]).get
    24 2 (by exact @boundg85) (by exact @boundg24) (by decide) (by decide)

noncomputable def site013956359v12 : LeafCertificates.Entry :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,12,false,6,LeafCertificates.tail PortBatch.entry013956359.tree 12 false g84 24 6
    (by exact @PortBatch.case013956359) (by exact @boundg84) (by decide) {12,11,13,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g89 : Edges 15 := [(0,1), (0,11), (2,1), (2,3), (2,8), (4,3), (5,3), (6,3), (7,3), (9,8), (10,8), (12,11), (12,13), (14,11)]

def g90 : Edges 9 := [(0,1), (0,5), (3,2), (4,2), (6,5), (6,7), (8,5)]

def g91 : Edges 6 := [(0,1), (0,2), (3,2), (3,4), (5,2)]

def g92 : Edges 3 := [(1,0), (2,0)]

theorem boundg91 : Universal (edge g91) 10 :=
  LeafCertificates.relabel g91 g9 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg9) (by decide)

theorem boundg92 : Universal (edge g92) 4 :=
  LeafCertificates.relabel g92 g78 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg78) (by decide)

theorem boundg90 : Universal (edge g90) 10 :=
  combine_pieces g90 g91 g92 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @boundg91) (by exact @boundg92) (by decide) (by decide)

noncomputable def a8roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 9 4 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 9)⟩, .inr ⟨(false,true),(1 : Fin 9)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 9)⟩, .inr ⟨(false,true),(3 : Fin 9)⟩, .inr ⟨(false,true),(4 : Fin 9)⟩, .inr ⟨(false,true),(5 : Fin 9)⟩, .inr ⟨(false,true),(6 : Fin 9)⟩, .inr ⟨(false,true),(7 : Fin 9)⟩, .inr ⟨(false,true),(8 : Fin 9)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g89) :=
  PortOrder.labelled g89 (PortOrder.four 0 9 4 0) (PortOrder.four 0 10 4 0) (PortOrder.four 0 10 13 0)
    (PortOrder.forests g3 g90 g6 g3) (PortOrder.four_bounds g3 g90 g6 g3 (by exact @boundg3) (by exact @boundg90) (by exact @boundg6) (by exact @boundg3))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g89.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g90 g6 g3) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g89))).get ([a8] : List (PortOrder.Rule (edge g89))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site013956359v13 : LeafCertificates.Entry :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,13,true,12,LeafCertificates.tail PortBatch.entry013956359.tree 13 true g89 28 12
    (by exact @PortBatch.case013956359) (by exact @boundg89) (by decide) {13,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site013956359v14 : LeafCertificates.Entry :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,14,true,12,LeafCertificates.tail PortBatch.entry013956359.tree 14 true g89 28 12
    (by exact @PortBatch.case013956359) (by exact @boundg89) (by decide) {14,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g93 : Edges 15 := [(0,1), (0,11), (2,1), (2,3), (2,8), (4,3), (5,3), (6,3), (7,3), (9,8), (10,8), (12,11), (12,13), (12,14)]

theorem boundg93 : Universal (edge g93) 28 :=
  LeafCertificates.relabel g93 g49 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg49) (by decide)

noncomputable def site013956359v15 : LeafCertificates.Entry :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,15,false,12,LeafCertificates.tail PortBatch.entry013956359.tree 15 false g93 28 12
    (by exact @PortBatch.case013956359) (by exact @boundg93) (by decide) {15,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
