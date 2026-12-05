import Sumner_ForkSavingsLabels
import Sumner_RootSlackLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkSavingsGroup6
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (13,12), (14,12), (15,12)]

def g1 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8)]

def g2 : Edges 12 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (8,7), (8,9), (8,10), (8,11)]

def g3 : Edges 1 := []

theorem boundg3 : Universal (edge g3) 1 :=
  LeafCertificates.relabel g3 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g2) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2) middle0grade 21 9 11 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (5,2,true,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2) (edge g3) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g4 : Edges 11 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0)]

def g5 : Edges 0 := []

def g6 : Edges 8 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0)]

def g7 : Edges 3 := []

def g8 : Edges 6 := [(2,1), (3,1), (4,1), (5,0)]

theorem boundg8 : Universal (edge g8) 6 :=
  LeafCertificates.relabel g8 PortPilot.g39 ([5, 1, 2, 3, 4, 0]).get true (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

def g6p1 : Rule (edge g6) :=
  labelled_rule g6 g3 g8 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg3) (by exact @boundg8) (by decide) (by decide)

def g9 : Edges 7 := [(1,0), (1,2), (3,2), (4,2), (5,1), (6,0)]

theorem boundg5 : Universal (edge g5) 0 :=
  LeafCertificates.relabel g5 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g10 : Edges 5 := [(2,1), (3,1), (4,0)]

theorem boundg10 : Universal (edge g10) 5 :=
  LeafCertificates.relabel g10 PortPilot.g35 ([4, 1, 2, 3, 0]).get true (by decide) (by decide) (by exact @PortPilot.boundg35) (by decide)

def g9p1 : Rule (edge g9) :=
  labelled_rule g9 g3 g10 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg3) (by exact @boundg10) (by decide) (by decide)

def g11 : Edges 6 := [(1,0), (1,2), (3,2), (4,1), (5,0)]

def g12 : Edges 4 := [(2,1), (3,0)]

theorem boundg12 : Universal (edge g12) 4 :=
  LeafCertificates.relabel g12 PortPilot.g25 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg25) (by decide)

def g11p1 : Rule (edge g11) :=
  labelled_rule g11 g3 g12 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg3) (by exact @boundg12) (by decide) (by decide)

def g13 : Edges 5 := [(1,0), (1,2), (3,1), (4,0)]

theorem boundg13 : Universal (edge g13) 5 :=
  LeafCertificates.relabel g13 PortBatch.g314 ([1, 0, 3, 4, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

def g11p3 : Rule (edge g11) :=
  labelled_rule g11 g5 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg5) (by exact @boundg13) (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 8 :=
  by_window ([g11p1, g11p3] : List (Rule (edge g11))).get 8 0 4 (by decide) (by decide)

def g9p3 : Rule (edge g9) :=
  labelled_rule g9 g5 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg5) (by exact @boundg11) (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 10 :=
  by_window ([g9p1, g9p3] : List (Rule (edge g9))).get 10 0 5 (by decide) (by decide)

def g6p3 : Rule (edge g6) :=
  labelled_rule g6 g5 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg5) (by exact @boundg9) (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 12 :=
  by_window ([g6p1, g6p3] : List (Rule (edge g6))).get 12 0 6 (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 3 :=
  LeafCertificates.relabel g7 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg4 : Universal (edge g4) 12 :=
  combine_pieces g4 g6 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    12 3 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g1p8 : Rule (edge g1) :=
  labelled_rule g1 g4 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

def g14 : Edges 10 := [(2,1), (3,1), (4,1), (5,0), (5,6), (7,6), (8,6), (9,6)]

def g15 : Edges 6 := [(1,0), (1,2), (3,2), (4,2), (5,2)]

def g16 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg15 : Universal (edge g15) 10 :=
  LeafCertificates.relabel g15 PortBatch.g546 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg546) (by decide)

theorem boundg16 : Universal (edge g16) 6 :=
  LeafCertificates.relabel g16 PortPilot.g40 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg14 : Universal (edge g14) 12 :=
  combine_pieces g14 g15 g16 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 6 (by exact @boundg15) (by exact @boundg16) (by decide) (by decide)

def g1p1 : Rule (edge g1) :=
  labelled_rule g1 g3 g14 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @boundg3) (by exact @boundg14) (by decide) (by decide)

def g17 : Edges 11 := [(1,0), (1,2), (3,2), (4,2), (5,1), (6,0), (6,7), (8,7), (9,7), (10,7)]

def g18 : Edges 11 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (7,6), (7,8), (7,9), (7,10)]

noncomputable def middle1grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g18) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g18) middle1grade 18 8 9 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (10,7,true,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g18) (edge g3) middle1grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g19 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,1), (6,0)]

theorem boundg19 : Universal (edge g19) 10 :=
  combine_pieces g19 g9 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @boundg9) (by exact @boundg7) (by decide) (by decide)

def g17p7 : Rule (edge g17) :=
  labelled_rule g17 g19 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg19) (by exact @boundg5) (by decide) (by decide)

def g20 : Edges 9 := [(2,1), (3,1), (4,0), (4,5), (6,5), (7,5), (8,5)]

def g21 : Edges 3 := [(1,0), (2,0)]

theorem boundg21 : Universal (edge g21) 4 :=
  LeafCertificates.relabel g21 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg20 : Universal (edge g20) 10 :=
  combine_pieces g20 g15 g21 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @boundg15) (by exact @boundg21) (by decide) (by decide)

def g17p1 : Rule (edge g17) :=
  labelled_rule g17 g3 g20 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 10 (by exact @boundg3) (by exact @boundg20) (by decide) (by decide)

def g22 : Edges 10 := [(1,0), (1,2), (3,2), (4,1), (5,0), (5,6), (7,6), (8,6), (9,6)]

def g23 : Edges 10 := [(0,1), (0,5), (1,4), (2,1), (2,3), (6,5), (6,7), (6,8), (6,9)]

noncomputable def middle2grade : Fin 10 → ℕ := ([0, 0, 0, 0, 0, 0, 8, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g23) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g23) middle2grade 16 7 8 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (9,6,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g23) (edge g3) middle2grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g24 : Edges 9 := [(0,1), (2,1), (3,0), (4,5), (6,5), (7,5), (8,5)]

theorem boundg24 : Universal (edge g24) 9 :=
  LeafCertificates.relabel g24 PortBatch.g627 ([1, 2, 3, 0, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg627) (by decide)

def g22p0 : Rule (edge g22) :=
  labelled_rule g22 g24 g5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg24) (by exact @boundg5) (by decide) (by decide)

def g25 : Edges 9 := [(1,0), (1,2), (3,2), (4,1), (6,5), (7,5), (8,5)]

def g26 : Edges 5 := [(1,0), (1,2), (3,2), (4,1)]

theorem boundg26 : Universal (edge g26) 5 :=
  LeafCertificates.relabel g26 g13 ([2, 1, 0, 4, 3]).get false (by decide) (by decide) (by exact @boundg13) (by decide)

theorem boundg25 : Universal (edge g25) 9 :=
  combine_pieces g25 g16 g26 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 5 (by exact @boundg16) (by exact @boundg26) (by decide) (by decide)

def g22p5 : Rule (edge g22) :=
  labelled_rule g22 g5 g25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg5) (by exact @boundg25) (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 16 :=
  ScoreSeed.by_scores ([g22p0, g22p5] : List (Rule (edge g22))).get 16 7 8 (by decide) (PortOrder.turn_middle (D:=edge g22) (E:=edge g23) (by decide) middle2 (by decide))

def g17p3 : Rule (edge g17) :=
  labelled_rule g17 g5 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 16 (by exact @boundg5) (by exact @boundg22) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 18 :=
  ScoreSeed.by_scores ([g17p7, g17p1, g17p3] : List (Rule (edge g17))).get 18 8 9 (by decide) (PortOrder.turn_middle (D:=edge g17) (E:=edge g18) (by decide) middle1 (by decide))

def g1p3 : Rule (edge g1) :=
  labelled_rule g1 g5 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 18 (by exact @boundg5) (by exact @boundg17) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 21 :=
  ScoreSeed.by_scores ([g1p8, g1p1, g1p3] : List (Rule (edge g1))).get 21 9 11 (by decide) (PortOrder.turn_middle (D:=edge g1) (E:=edge g2) (by decide) middle0 (by decide))

def g27 : Edges 11 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (8,7), (9,7), (10,7)]

def g28 : Edges 7 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1)]

theorem boundg28 : Universal (edge g28) 10 :=
  LeafCertificates.relabel g28 PortBatch.g898 ([5, 0, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg898) (by decide)

theorem boundg27 : Universal (edge g27) 13 :=
  combine_pieces g27 g28 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 6 (by exact @boundg28) (by exact @boundg16) (by decide) (by decide)

def site108Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site108Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site108 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-327287859" g0 12 true site108Leaves g1 0 7 site108Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=21) (C:=13) (by exact @boundg1)
    (RootSlack.without_certificate g1 7 g27 ([0, 1, 2, 3, 4, 5, 6, 0, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg27))

def g29 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (13,12), (14,12), (15,12)]

def g30 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11)]

def g31 : Edges 2 := [(1,0)]

def g32 : Edges 8 := [(0,1), (2,1), (3,1), (4,5), (4,6), (4,7)]

theorem boundg31 : Universal (edge g31) 2 :=
  LeafCertificates.relabel g31 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g33 : Edges 4 := [(0,1), (2,1), (3,1)]

def g34 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg33 : Universal (edge g33) 6 :=
  LeafCertificates.relabel g33 g16 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg16) (by decide)

theorem boundg34 : Universal (edge g34) 6 :=
  LeafCertificates.relabel g34 g33 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg33) (by decide)

theorem boundg32 : Universal (edge g32) 10 :=
  combine_pieces g32 g33 g34 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3]).get
    6 6 (by exact @boundg33) (by exact @boundg34) (by decide) (by decide)

noncomputable def a0roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 8 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g30) :=
  PortOrder.labelled g30 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g5 g31 g32 g5) (PortOrder.four_bounds g5 g31 g32 g5 (by exact @boundg5) (by exact @boundg31) (by exact @boundg32) (by exact @boundg5))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g30.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g5 g31 g32 g5) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g30))).get ([a0] : List (PortOrder.Rule (edge g30))).get 22 11 (by decide) (by decide) (by decide)

def g35 : Edges 11 := [(2,1), (3,1), (4,0), (4,5), (6,5), (7,0), (7,8), (7,9), (7,10)]

def g36 : Edges 8 := [(1,0), (1,2), (3,2), (4,0), (4,5), (4,6), (4,7)]

theorem boundg36 : Universal (edge g36) 14 :=
  LeafCertificates.relabel g36 PortBatch.g668 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg668) (by decide)

theorem boundg35 : Universal (edge g35) 14 :=
  combine_pieces g35 g36 g21 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 4 (by exact @boundg36) (by exact @boundg21) (by decide) (by decide)

def site109Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site109Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site109 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-328613536" g29 12 true site109Leaves g30 0 1 site109Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=14) (by exact @boundg30)
    (RootSlack.without_certificate g30 1 g35 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg35))

def g37 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (13,12), (14,12), (15,12)]

def g38 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8)]

def g39 : Edges 12 := [(0,1), (0,5), (0,8), (2,1), (2,3), (2,4), (6,5), (6,7), (8,9), (8,10), (8,11)]

noncomputable def middle3grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g39) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g39) middle3grade 20 8 11 {8}
    [(0,8,false,0), (1,0,true,0), (5,0,true,0), (2,1,false,0), (6,5,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g39) (edge g3) middle3grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g40 : Edges 11 := [(0,1), (2,1), (3,1), (4,5), (6,5), (8,7), (9,7), (10,7)]

def g41 : Edges 7 := [(0,1), (2,1), (4,3), (5,3), (6,3)]

theorem boundg41 : Universal (edge g41) 8 :=
  LeafCertificates.relabel g41 PortBatch.g655 ([5, 4, 6, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg40 : Universal (edge g40) 12 :=
  combine_pieces g40 g33 g41 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg33) (by exact @boundg41) (by decide) (by decide)

def g38p0 : Rule (edge g38) :=
  labelled_rule g38 g40 g5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg40) (by exact @boundg5) (by decide) (by decide)

def g42 : Edges 11 := [(2,1), (3,1), (4,0), (4,5), (6,5), (7,0), (8,7), (9,7), (10,7)]

def g43 : Edges 8 := [(1,0), (1,2), (3,2), (4,0), (5,4), (6,4), (7,4)]

def g44 : Edges 7 := [(2,1), (3,0), (4,3), (5,3), (6,3)]

theorem boundg44 : Universal (edge g44) 7 :=
  LeafCertificates.relabel g44 PortPilot.g9 ([5, 6, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

def g43p1 : Rule (edge g43) :=
  labelled_rule g43 g5 g44 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg5) (by exact @boundg44) (by decide) (by decide)

def g45 : Edges 4 := [(1,0), (1,2), (3,2)]

theorem boundg45 : Universal (edge g45) 4 :=
  LeafCertificates.relabel g45 PortBatch.g8 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g43p4 : Rule (edge g43) :=
  labelled_rule g43 g7 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg7) (by exact @boundg45) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 10 :=
  by_window ([g43p1, g43p4] : List (Rule (edge g43))).get 10 0 4 (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 12 :=
  combine_pieces g42 g43 g21 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 4 (by exact @boundg43) (by exact @boundg21) (by decide) (by decide)

def g38p1 : Rule (edge g38) :=
  labelled_rule g38 g5 g42 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg5) (by exact @boundg42) (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 20 :=
  ScoreSeed.by_scores ([g38p0, g38p1] : List (Rule (edge g38))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g38) (E:=edge g39) (by decide) middle3 (by decide))

def site110Leaves : Fin 3 ↪ Fin 16 := ⟨([9, 10, 11]).get,by decide⟩
def site110Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site110 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-328613542" g37 8 true site110Leaves g38 0 1 site110Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=12) (by exact @boundg38)
    (RootSlack.without_certificate g38 1 g42 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg42))

def site111Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site111Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site111 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-328613542" g37 12 true site111Leaves g38 0 1 site111Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=12) (by exact @boundg38)
    (RootSlack.without_certificate g38 1 g42 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg42))

def g46 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (8,11), (12,0), (13,12), (14,12), (15,12)]

def g47 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (8,11)]

def g48 : Edges 7 := [(0,1), (2,1), (3,1), (5,4), (5,6)]

theorem boundg48 : Universal (edge g48) 8 :=
  LeafCertificates.relabel g48 PortBatch.g652 ([0, 1, 2, 3, 5, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

noncomputable def a1roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 7 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g47) :=
  PortOrder.labelled g47 (PortOrder.four 0 3 7 0) (PortOrder.four 0 3 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests g5 g7 g48 g5) (PortOrder.four_bounds g5 g7 g48 g5 (by exact @boundg5) (by exact @boundg7) (by exact @boundg48) (by exact @boundg5))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g47.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g5 g7 g48 g5) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g47))).get ([a1] : List (PortOrder.Rule (edge g47))).get 22 11 (by decide) (by decide) (by decide)

def g49 : Edges 11 := [(2,1), (3,1), (4,0), (5,4), (5,6), (7,0), (7,8), (7,9), (7,10)]

def g50 : Edges 8 := [(1,0), (2,1), (2,3), (4,0), (4,5), (4,6), (4,7)]

theorem boundg50 : Universal (edge g50) 14 :=
  LeafCertificates.relabel g50 PortBatch.g674 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg674) (by decide)

theorem boundg49 : Universal (edge g49) 14 :=
  combine_pieces g49 g50 g21 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 4 (by exact @boundg50) (by exact @boundg21) (by decide) (by decide)

def site112Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site112Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site112 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-328613546" g46 12 true site112Leaves g47 0 1 site112Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=14) (by exact @boundg47)
    (RootSlack.without_certificate g47 1 g49 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg49))

def g51 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (13,12), (14,12), (15,12)]

def g52 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8)]

def g53 : Edges 12 := [(0,1), (0,5), (0,8), (2,1), (2,3), (2,4), (5,6), (7,6), (8,9), (8,10), (8,11)]

noncomputable def middle4grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g53) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g53) middle4grade 20 8 11 {8}
    [(0,8,false,0), (1,0,true,0), (5,0,true,0), (2,1,false,0), (6,5,true,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g53) (edge g3) middle4grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g54 : Edges 11 := [(0,1), (2,1), (3,1), (5,4), (5,6), (8,7), (9,7), (10,7)]

def g55 : Edges 7 := [(1,0), (1,2), (4,3), (5,3), (6,3)]

theorem boundg55 : Universal (edge g55) 8 :=
  LeafCertificates.relabel g55 g48 ([4, 5, 6, 1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg48) (by decide)

theorem boundg54 : Universal (edge g54) 12 :=
  combine_pieces g54 g33 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg33) (by exact @boundg55) (by decide) (by decide)

def g52p0 : Rule (edge g52) :=
  labelled_rule g52 g54 g5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg54) (by exact @boundg5) (by decide) (by decide)

def g56 : Edges 11 := [(2,1), (3,1), (4,0), (5,4), (5,6), (7,0), (8,7), (9,7), (10,7)]

def g57 : Edges 8 := [(1,0), (2,1), (2,3), (4,0), (5,4), (6,4), (7,4)]

def g58 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg58 : Universal (edge g58) 4 :=
  LeafCertificates.relabel g58 PortPilot.g29 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g57p4 : Rule (edge g57) :=
  labelled_rule g57 g7 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg7) (by exact @boundg58) (by decide) (by decide)

def g59 : Edges 7 := [(1,0), (3,0), (4,3), (5,3), (6,3)]

def g60 : Edges 6 := [(1,0), (2,0), (3,2), (4,2), (5,2)]

def g60p2 : Rule (edge g60) :=
  labelled_rule g60 g7 g31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 2 (by exact @boundg7) (by exact @boundg31) (by decide) (by decide)

def g61 : Edges 5 := [(1,0), (2,0), (3,2), (4,2)]

theorem boundg61 : Universal (edge g61) 5 :=
  LeafCertificates.relabel g61 PortBatch.g358 ([1, 2, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

def g60p3 : Rule (edge g60) :=
  labelled_rule g60 g5 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg5) (by exact @boundg61) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 8 :=
  by_window ([g60p2, g60p3] : List (Rule (edge g60))).get 8 0 2 (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 8 :=
  combine_pieces g59 g60 g3 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg60) (by exact @boundg3) (by decide) (by decide)

def g57p2 : Rule (edge g57) :=
  labelled_rule g57 g5 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg5) (by exact @boundg59) (by decide) (by decide)

def g62 : Edges 2 := [(0,1)]

def g63 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg62 : Universal (edge g62) 2 :=
  LeafCertificates.relabel g62 g31 ([1, 0]).get false (by decide) (by decide) (by exact @boundg31) (by decide)

theorem boundg63 : Universal (edge g63) 7 :=
  LeafCertificates.relabel g63 PortPilot.g3 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

def g57p1 : Rule (edge g57) :=
  labelled_rule g57 g62 g63 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 7 (by exact @boundg62) (by exact @boundg63) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 10 :=
  by_window ([g57p4, g57p2, g57p1] : List (Rule (edge g57))).get 10 0 4 (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 12 :=
  combine_pieces g56 g57 g21 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 4 (by exact @boundg57) (by exact @boundg21) (by decide) (by decide)

def g52p1 : Rule (edge g52) :=
  labelled_rule g52 g5 g56 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg5) (by exact @boundg56) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 20 :=
  ScoreSeed.by_scores ([g52p0, g52p1] : List (Rule (edge g52))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g52) (E:=edge g53) (by decide) middle4 (by decide))

def site113Leaves : Fin 3 ↪ Fin 16 := ⟨([9, 10, 11]).get,by decide⟩
def site113Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site113 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-328613552" g51 8 true site113Leaves g52 0 1 site113Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=12) (by exact @boundg52)
    (RootSlack.without_certificate g52 1 g56 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg56))

def site114Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site114Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site114 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-328613552" g51 12 true site114Leaves g52 0 1 site114Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=12) (by exact @boundg52)
    (RootSlack.without_certificate g52 1 g56 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg56))

def g64 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (13,12), (14,12), (15,12)]

def g65 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11)]

def g66 : Edges 11 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6)]

def g67 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6)]

def g68 : Edges 7 := [(1,0), (2,1), (2,3), (2,4), (6,5)]

theorem boundg68 : Universal (edge g68) 7 :=
  LeafCertificates.relabel g68 PortPilot.g86 ([4, 0, 1, 2, 3, 6, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg86) (by decide)

def g67p5 : Rule (edge g67) :=
  labelled_rule g67 g5 g68 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg5) (by exact @boundg68) (by decide) (by decide)

def g69 : Edges 3 := [(0,1), (0,2)]

theorem boundg69 : Universal (edge g69) 4 :=
  LeafCertificates.relabel g69 g21 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg21) (by decide)

def g67p1 : Rule (edge g67) :=
  labelled_rule g67 g69 g45 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg69) (by exact @boundg45) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 11 :=
  by_window ([g67p5, g67p1] : List (Rule (edge g67))).get 11 0 4 (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 11 :=
  combine_pieces g66 g67 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    11 3 (by exact @boundg67) (by exact @boundg7) (by decide) (by decide)

def g65p8 : Rule (edge g65) :=
  labelled_rule g65 g5 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg5) (by exact @boundg66) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 22 :=
  by_window ([g65p8] : List (Rule (edge g65))).get 22 0 11 (by decide) (by decide)

def site115Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site115Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site115 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-328613576" g64 12 true site115Leaves g65 0 8 site115Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=11) (by exact @boundg65)
    (RootSlack.without_certificate g65 8 g66 ([0, 1, 2, 3, 4, 5, 6, 7, 0, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg66))

def g70 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (13,12), (14,12), (15,12)]

def g71 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8)]

def g71p1 : Rule (edge g71) :=
  labelled_rule g71 g69 g43 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @boundg69) (by exact @boundg43) (by decide) (by decide)

def g72 : Edges 11 := [(1,0), (4,0), (4,5), (6,5), (7,0), (8,7), (9,7), (10,7)]

def g73 : Edges 9 := [(1,0), (2,0), (2,3), (4,3), (5,0), (6,5), (7,5), (8,5)]

def g74 : Edges 2 := []

def g75 : Edges 9 := [(0,1), (0,2), (0,5), (3,2), (3,4), (5,6), (5,7), (5,8)]

noncomputable def middle5grade : Fin 9 → ℕ := ([0, 0, 0, 0, 0, 7, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g75) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g75) middle5grade 14 6 7 {5}
    [(0,5,false,0), (6,5,true,0), (1,0,true,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g75) (edge g3) middle5grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g76 : Edges 8 := [(1,2), (3,2), (5,4), (6,4), (7,4)]

def g77 : Edges 4 := [(1,2), (3,2)]

theorem boundg77 : Universal (edge g77) 4 :=
  LeafCertificates.relabel g77 PortBatch.g550 ([0, 2, 1, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

theorem boundg76 : Universal (edge g76) 8 :=
  combine_pieces g76 g16 g77 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg16) (by exact @boundg77) (by decide) (by decide)

def g73p0 : Rule (edge g73) :=
  labelled_rule g73 g76 g5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg76) (by exact @boundg5) (by decide) (by decide)

def g78 : Edges 8 := [(1,0), (3,2), (4,0), (5,4), (6,4), (7,4)]

theorem boundg78 : Universal (edge g78) 8 :=
  combine_pieces g78 g60 g31 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg60) (by exact @boundg31) (by decide) (by decide)

def g73p2 : Rule (edge g73) :=
  labelled_rule g73 g5 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg5) (by exact @boundg78) (by decide) (by decide)

theorem boundg73 : Universal (edge g73) 14 :=
  ScoreSeed.by_scores ([g73p0, g73p2] : List (Rule (edge g73))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge g73) (E:=edge g75) (by decide) middle5 (by decide))

theorem boundg74 : Universal (edge g74) 2 :=
  LeafCertificates.relabel g74 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg72 : Universal (edge g72) 14 :=
  combine_pieces g72 g73 g74 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @boundg73) (by exact @boundg74) (by decide) (by decide)

def g71p2 : Rule (edge g71) :=
  labelled_rule g71 g5 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg5) (by exact @boundg72) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 20 :=
  by_window ([g71p1, g71p2] : List (Rule (edge g71))).get 20 0 10 (by decide) (by decide)

def site116Leaves : Fin 3 ↪ Fin 16 := ⟨([9, 10, 11]).get,by decide⟩
def site116Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site116 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-328613582" g70 8 true site116Leaves g71 0 2 site116Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=14) (by exact @boundg71)
    (RootSlack.without_certificate g71 2 g72 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg72))

def site117Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site117Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site117 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-328613582" g70 12 true site117Leaves g71 0 2 site117Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=14) (by exact @boundg71)
    (RootSlack.without_certificate g71 2 g72 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg72))

def g79 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (8,11), (12,0), (13,12), (14,12), (15,12)]

def g80 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (8,11)]

def g81 : Edges 11 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7)]

def g82 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7)]

def g83 : Edges 7 := [(1,0), (4,0), (5,4), (5,6)]

def g84 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg84 : Universal (edge g84) 5 :=
  PortSmall.certified g84 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 2, 4]).get, ([2, 1, 4, 3, 0]).get, ([2, 4, 1, 0, 3]).get, ([1, 0, 4, 2, 3]).get, ([3, 0, 2, 1, 4]).get, ([0, 2, 3, 1, 4]).get, ([2, 1, 0, 3, 4]).get] (by decide) (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 7 :=
  combine_pieces g83 g84 g74 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg84) (by exact @boundg74) (by decide) (by decide)

def g82p2 : Rule (edge g82) :=
  labelled_rule g82 g5 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg5) (by exact @boundg83) (by decide) (by decide)

def g82p1 : Rule (edge g82) :=
  labelled_rule g82 g69 g58 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg69) (by exact @boundg58) (by decide) (by decide)

theorem boundg82 : Universal (edge g82) 11 :=
  by_window ([g82p2, g82p1] : List (Rule (edge g82))).get 11 0 4 (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 11 :=
  combine_pieces g81 g82 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    11 3 (by exact @boundg82) (by exact @boundg7) (by decide) (by decide)

def g80p8 : Rule (edge g80) :=
  labelled_rule g80 g5 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg5) (by exact @boundg81) (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 22 :=
  by_window ([g80p8] : List (Rule (edge g80))).get 22 0 11 (by decide) (by decide)

def site118Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site118Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site118 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-328613586" g79 12 true site118Leaves g80 0 8 site118Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=11) (by exact @boundg80)
    (RootSlack.without_certificate g80 8 g81 ([0, 1, 2, 3, 4, 5, 6, 7, 0, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg81))

def g85 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (13,12), (14,12), (15,12)]

def g86 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8)]

def g87 : Edges 11 := [(1,0), (4,0), (5,4), (5,6), (7,0), (8,7), (9,7), (10,7)]

def g88 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (5,0), (6,5), (7,5), (8,5)]

def g88p5 : Rule (edge g88) :=
  labelled_rule g88 g7 g84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 5 (by exact @boundg7) (by exact @boundg84) (by decide) (by decide)

def g88p1 : Rule (edge g88) :=
  labelled_rule g88 g5 g57 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg5) (by exact @boundg57) (by decide) (by decide)

def g88p2 : Rule (edge g88) :=
  labelled_rule g88 g62 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 8 (by exact @boundg62) (by exact @boundg60) (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 12 :=
  by_window ([g88p5, g88p1, g88p2] : List (Rule (edge g88))).get 12 0 5 (by decide) (by decide)

theorem boundg87 : Universal (edge g87) 12 :=
  combine_pieces g87 g88 g74 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg88) (by exact @boundg74) (by decide) (by decide)

def g86p2 : Rule (edge g86) :=
  labelled_rule g86 g5 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg5) (by exact @boundg87) (by decide) (by decide)

def g86p1 : Rule (edge g86) :=
  labelled_rule g86 g69 g57 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @boundg69) (by exact @boundg57) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 20 :=
  by_window ([g86p2, g86p1] : List (Rule (edge g86))).get 20 0 10 (by decide) (by decide)

def site119Leaves : Fin 3 ↪ Fin 16 := ⟨([9, 10, 11]).get,by decide⟩
def site119Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site119 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-328613592" g85 8 true site119Leaves g86 0 2 site119Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=12) (by exact @boundg86)
    (RootSlack.without_certificate g86 2 g87 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg87))

def site120Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site120Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site120 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-328613592" g85 12 true site120Leaves g86 0 2 site120Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=12) (by exact @boundg86)
    (RootSlack.without_certificate g86 2 g87 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg87))

end SumnerLocal.ThreeArmBounds.Pivot.ForkSavingsGroup6
