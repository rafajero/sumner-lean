import Sumner_RootSlackLabels
import Sumner_InputTree

namespace SumnerLocal.ThreeArmBounds.Pivot.RootSlackBounds
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 14 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (7,8), (9,8), (10,8), (11,0), (11,12), (13,12)]

def g1 : Edges 0 := []

def g2 : Edges 2 := [(1,0)]

def g3 : Edges 10 := [(0,1), (1,2), (3,2), (4,2), (5,6), (6,7), (8,7), (9,7)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

theorem boundg2 : Universal (edge g2) 2 :=
  LeafCertificates.relabel g2 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

theorem boundg3 : Universal (edge g3) 12 :=
  LeafCertificates.relabel g3 PortBatch.g756 ([2, 1, 0, 3, 4, 7, 6, 5, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg756) (by decide)

noncomputable def a0roles : Fin 14 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 2 10 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 12 12 0)
    (PortOrder.forests g1 g2 g3 g1) (PortOrder.four_bounds g1 g2 g3 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg3) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g3 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg0 : Universal (edge g0) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g0))).get ([a0] : List (PortOrder.Rule (edge g0))).get 26 13 (by decide) (by decide) (by decide)

def g4 : Edges 13 := [(1,2), (3,2), (4,2), (5,0), (5,6), (6,7), (8,7), (9,7), (10,0), (10,11), (12,11)]

def g5 : Edges 9 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7)]

def g6 : Edges 4 := [(0,1), (2,1), (3,1)]

def g7 : Edges 8 := [(1,2), (3,2), (4,2), (5,0), (5,6), (7,6)]

def g8 : Edges 4 := [(1,0), (1,2), (3,2)]

theorem boundg6 : Universal (edge g6) 6 :=
  LeafCertificates.relabel g6 PortPilot.g40 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg8 : Universal (edge g8) 4 :=
  LeafCertificates.relabel g8 PortBatch.g8 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem boundg7 : Universal (edge g7) 8 :=
  combine_pieces g7 g6 g8 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3]).get
    6 4 (by exact @boundg6) (by exact @boundg8) (by decide) (by decide)

def g5p1 : Rule (edge g5) :=
  labelled_rule g5 g1 g7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg7) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 16 :=
  by_window ([g5p1] : List (Rule (edge g5))).get 16 0 8 (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 16 :=
  combine_pieces g4 g5 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 6 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g9 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (7,8), (9,8), (10,8), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g10 : Edges 14 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (8,10), (11,0), (11,12), (13,12)]

def g11 : Edges 10 := [(0,1), (1,2), (3,2), (4,2), (5,6), (7,6), (7,8), (7,9)]

theorem boundg11 : Universal (edge g11) 12 :=
  LeafCertificates.relabel g11 PortBatch.g572 ([0, 1, 2, 3, 4, 8, 7, 6, 5, 9]).get true (by decide) (by decide) (by exact @PortBatch.boundg572) (by decide)

noncomputable def a1roles : Fin 14 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g10) :=
  PortOrder.labelled g10 (PortOrder.four 0 2 10 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 12 12 0)
    (PortOrder.forests g1 g2 g11 g1) (PortOrder.four_bounds g1 g2 g11 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg11) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g10.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g11 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g10))).get ([a1] : List (PortOrder.Rule (edge g10))).get 26 13 (by decide) (by decide) (by decide)

def g12 : Edges 13 := [(1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (7,8), (7,9), (10,0), (10,11), (12,11)]

def g13 : Edges 9 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7)]

def g14 : Edges 8 := [(2,1), (2,3), (2,4), (5,0), (5,6), (7,6)]

theorem boundg14 : Universal (edge g14) 8 :=
  LeafCertificates.relabel g14 g7 ([7, 1, 2, 3, 4, 6, 5, 0]).get true (by decide) (by decide) (by exact @boundg7) (by decide)

def g13p1 : Rule (edge g13) :=
  labelled_rule g13 g1 g14 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg14) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 16 :=
  by_window ([g13p1] : List (Rule (edge g13))).get 16 0 8 (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 16 :=
  combine_pieces g12 g13 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 6 (by exact @boundg13) (by exact @boundg6) (by decide) (by decide)

def g15 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (8,10), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g16 : Edges 14 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (9,8), (10,8), (11,0), (11,12), (13,12)]

def g17 : Edges 10 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (8,7), (9,7)]

theorem boundg17 : Universal (edge g17) 12 :=
  LeafCertificates.relabel g17 PortBatch.g558 ([5, 6, 7, 8, 9, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg558) (by decide)

noncomputable def a2roles : Fin 14 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g16) :=
  PortOrder.labelled g16 (PortOrder.four 0 2 10 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 12 12 0)
    (PortOrder.forests g1 g2 g17 g1) (PortOrder.four_bounds g1 g2 g17 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg17) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g16.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g17 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g16))).get ([a2] : List (PortOrder.Rule (edge g16))).get 26 13 (by decide) (by decide) (by decide)

def g18 : Edges 13 := [(1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,7), (9,7), (10,0), (10,11), (12,11)]

def g19 : Edges 9 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7)]

def g20 : Edges 8 := [(1,0), (2,1), (5,0), (5,6), (7,6)]

def g21 : Edges 6 := [(1,0), (2,1), (3,0), (3,4), (5,4)]

def g22 : Edges 2 := []

def g23 : Edges 1 := []

theorem boundg23 : Universal (edge g23) 1 :=
  LeafCertificates.relabel g23 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

def g21p1 : Rule (edge g21) :=
  labelled_rule g21 g23 g8 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg23) (by exact @boundg8) (by decide) (by decide)

def g24 : Edges 5 := [(1,0), (2,1), (4,3)]

theorem boundg24 : Universal (edge g24) 5 :=
  LeafCertificates.relabel g24 PortPilot.g21 ([2, 1, 3, 0, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg21) (by decide)

def g21p3 : Rule (edge g21) :=
  labelled_rule g21 g1 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg24) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 8 :=
  by_window ([g21p1, g21p3] : List (Rule (edge g21))).get 8 0 4 (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 2 :=
  LeafCertificates.relabel g22 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg20 : Universal (edge g20) 8 :=
  combine_pieces g20 g21 g22 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg21) (by exact @boundg22) (by decide) (by decide)

def g19p3 : Rule (edge g19) :=
  labelled_rule g19 g20 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg20) (by exact @boundg1) (by decide) (by decide)

def g19p1 : Rule (edge g19) :=
  labelled_rule g19 g6 g8 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    6 4 (by exact @boundg6) (by exact @boundg8) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 12 :=
  by_window ([g19p3, g19p1] : List (Rule (edge g19))).get 12 6 0 (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 15 :=
  combine_pieces g18 g19 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @boundg19) (by exact @boundg6) (by decide) (by decide)

def g25 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (9,8), (10,8), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g26 : Edges 14 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (8,9), (8,10), (11,0), (11,12), (13,12)]

def g27 : Edges 10 := [(0,1), (1,2), (3,2), (4,2), (6,5), (7,6), (7,8), (7,9)]

theorem boundg27 : Universal (edge g27) 12 :=
  LeafCertificates.relabel g27 PortBatch.g575 ([8, 7, 6, 5, 9, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg575) (by decide)

noncomputable def a3roles : Fin 14 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g26) :=
  PortOrder.labelled g26 (PortOrder.four 0 2 10 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 12 12 0)
    (PortOrder.forests g1 g2 g27 g1) (PortOrder.four_bounds g1 g2 g27 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg27) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g26.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g27 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g26))).get ([a3] : List (PortOrder.Rule (edge g26))).get 26 13 (by decide) (by decide) (by decide)

def g28 : Edges 13 := [(1,2), (3,2), (4,2), (5,0), (6,5), (7,6), (7,8), (7,9), (10,0), (10,11), (12,11)]

def g29 : Edges 9 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7)]

def g30 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,6), (7,6)]

def g31 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

def g32 : Edges 3 := [(0,1), (2,1)]

theorem boundg31 : Universal (edge g31) 7 :=
  LeafCertificates.relabel g31 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg32 : Universal (edge g32) 4 :=
  LeafCertificates.relabel g32 PortPilot.g36 ([1, 0, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg30 : Universal (edge g30) 9 :=
  combine_pieces g30 g31 g32 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    7 4 (by exact @boundg31) (by exact @boundg32) (by decide) (by decide)

def g29p0 : Rule (edge g29) :=
  labelled_rule g29 g30 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @boundg30) (by exact @boundg1) (by decide) (by decide)

def g33 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg33 : Universal (edge g33) 6 :=
  LeafCertificates.relabel g33 g6 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg6) (by decide)

def g29p1 : Rule (edge g29) :=
  labelled_rule g29 g33 g8 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    6 4 (by exact @boundg33) (by exact @boundg8) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 13 :=
  by_window ([g29p0, g29p1] : List (Rule (edge g29))).get 13 6 0 (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 15 :=
  combine_pieces g28 g29 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @boundg29) (by exact @boundg6) (by decide) (by decide)

def g34 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (8,9), (8,10), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g35 : Edges 14 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (11,12), (13,12)]

def g36 : Edges 10 := [(0,1), (1,2), (3,2), (4,2), (6,5), (7,6), (8,7), (9,7)]

theorem boundg36 : Universal (edge g36) 11 :=
  LeafCertificates.relabel g36 PortBatch.g580 ([8, 7, 6, 5, 9, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg580) (by decide)

noncomputable def a4roles : Fin 14 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g35) :=
  PortOrder.labelled g35 (PortOrder.four 0 2 10 0) (PortOrder.four 0 2 11 0) (PortOrder.four 0 12 11 0)
    (PortOrder.forests g1 g2 g36 g1) (PortOrder.four_bounds g1 g2 g36 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg36) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g35.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g36 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g35))).get ([a4] : List (PortOrder.Rule (edge g35))).get 26 13 (by decide) (by decide) (by decide)

def g37 : Edges 13 := [(1,2), (3,2), (4,2), (5,0), (6,5), (7,6), (8,7), (9,7), (10,0), (10,11), (12,11)]

def g38 : Edges 9 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (6,7), (8,7)]

def g39 : Edges 8 := [(1,0), (2,1), (3,2), (4,3), (5,3), (7,6)]

def g40 : Edges 6 := [(1,0), (2,1), (3,2), (4,3), (5,3)]

theorem boundg40 : Universal (edge g40) 7 :=
  LeafCertificates.relabel g40 PortBatch.g584 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

theorem boundg39 : Universal (edge g39) 8 :=
  combine_pieces g39 g40 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    7 2 (by exact @boundg40) (by exact @boundg2) (by decide) (by decide)

def g38p6 : Rule (edge g38) :=
  labelled_rule g38 g1 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg39) (by decide) (by decide)

def g41 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg41 : Universal (edge g41) 5 :=
  LeafCertificates.relabel g41 PortPilot.g16 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

def g38p1 : Rule (edge g38) :=
  labelled_rule g38 g41 g8 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    5 4 (by exact @boundg41) (by exact @boundg8) (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 13 :=
  by_window ([g38p6, g38p1] : List (Rule (edge g38))).get 13 0 4 (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 15 :=
  combine_pieces g37 g38 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @boundg38) (by exact @boundg6) (by decide) (by decide)

def g42 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g43 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (8,10), (11,0), (11,12), (13,12)]

noncomputable def middle0grade : Fin 14 → ℕ := ([0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g43) 26 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g43) middle0grade 26 12 15 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,true,0), (12,11,true,0), (8,7,false,0), (13,12,false,0), (9,8,true,0), (10,8,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g43) (edge g23) middle0grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g44 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (5,6), (7,6), (7,8), (7,9), (10,11), (12,11)]

def g45 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

def g46 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,6), (7,6)]

theorem boundg45 : Universal (edge g45) 8 :=
  LeafCertificates.relabel g45 PortBatch.g33 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

theorem boundg46 : Universal (edge g46) 9 :=
  combine_pieces g46 g45 g32 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    8 4 (by exact @boundg45) (by exact @boundg32) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 14 :=
  combine_pieces g44 g45 g46 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    8 9 (by exact @boundg45) (by exact @boundg46) (by decide) (by decide)

def g43p0 : Rule (edge g43) :=
  labelled_rule g43 g44 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg44) (by exact @boundg1) (by decide) (by decide)

def g47 : Edges 13 := [(2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8), (7,9), (10,0), (10,11), (12,11)]

theorem boundg47 : Universal (edge g47) 16 :=
  combine_pieces g47 g13 g33 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 6 (by exact @boundg13) (by exact @boundg33) (by decide) (by decide)

def g43p1 : Rule (edge g43) :=
  labelled_rule g43 g1 g47 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg1) (by exact @boundg47) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 26 :=
  ScoreSeed.by_scores ([g43p0, g43p1] : List (Rule (edge g43))).get 26 12 15 (by decide) middle0

def g48 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (8,10), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g49 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (9,8), (10,8), (11,0), (11,12), (13,12)]

noncomputable def middle1grade : Fin 14 → ℕ := ([0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g49) 26 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g49) middle1grade 26 12 14 {3}
    [(2,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,false,0), (12,11,true,0), (8,7,true,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (4,3,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g49) (edge g23) middle1grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g50 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (8,7), (9,7), (10,11), (12,11)]

def g51 : Edges 8 := [(1,0), (1,2), (3,2), (4,2), (5,6), (7,6)]

theorem boundg51 : Universal (edge g51) 9 :=
  LeafCertificates.relabel g51 PortBatch.g548 ([0, 4, 5, 6, 7, 2, 1, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg548) (by decide)

theorem boundg50 : Universal (edge g50) 14 :=
  combine_pieces g50 g45 g51 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    8 9 (by exact @boundg45) (by exact @boundg51) (by decide) (by decide)

def g49p0 : Rule (edge g49) :=
  labelled_rule g49 g50 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg50) (by exact @boundg1) (by decide) (by decide)

def g52 : Edges 13 := [(2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,7), (9,7), (10,0), (10,11), (12,11)]

theorem boundg52 : Universal (edge g52) 15 :=
  combine_pieces g52 g19 g33 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @boundg19) (by exact @boundg33) (by decide) (by decide)

def g49p1 : Rule (edge g49) :=
  labelled_rule g49 g1 g52 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg1) (by exact @boundg52) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 26 :=
  ScoreSeed.by_scores ([g49p0, g49p1] : List (Rule (edge g49))).get 26 12 14 (by decide) middle1

def g53 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (9,8), (10,8), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g54 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (8,9), (8,10), (11,0), (11,12), (13,12)]

def g55 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (7,8), (7,9)]

theorem boundg55 : Universal (edge g55) 12 :=
  LeafCertificates.relabel g55 g17 ([5, 6, 7, 8, 9, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg17) (by decide)

noncomputable def a5roles : Fin 14 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g54) :=
  PortOrder.labelled g54 (PortOrder.four 0 2 10 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 12 12 0)
    (PortOrder.forests g1 g2 g55 g1) (PortOrder.four_bounds g1 g2 g55 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg55) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g54.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g55 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g54))).get ([a5] : List (PortOrder.Rule (edge g54))).get 26 13 (by decide) (by decide) (by decide)

def g56 : Edges 13 := [(2,1), (2,3), (2,4), (5,0), (6,5), (7,6), (7,8), (7,9), (10,0), (10,11), (12,11)]

theorem boundg56 : Universal (edge g56) 15 :=
  combine_pieces g56 g29 g33 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @boundg29) (by exact @boundg33) (by decide) (by decide)

def g57 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (8,9), (8,10), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g58 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (11,12), (13,12)]

def g59 : Edges 14 := [(0,1), (0,6), (0,11), (2,1), (2,3), (4,3), (5,3), (6,7), (7,8), (8,9), (8,10), (12,11), (12,13)]

noncomputable def middle2grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g59) 25 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g59) middle2grade 25 10 13 {8}
    [(7,8,false,0), (6,7,false,0), (0,6,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (12,11,false,0), (3,2,true,0), (13,12,true,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g59) (edge g23) middle2grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g60 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7), (10,11), (12,11)]

def g61 : Edges 8 := [(1,0), (2,1), (3,2), (4,2), (5,6), (7,6)]

def g62 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg62 : Universal (edge g62) 6 :=
  LeafCertificates.relabel g62 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg61 : Universal (edge g61) 9 :=
  combine_pieces g61 g62 g32 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    6 4 (by exact @boundg62) (by exact @boundg32) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 14 :=
  combine_pieces g60 g45 g61 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    8 9 (by exact @boundg45) (by exact @boundg61) (by decide) (by decide)

def g58p0 : Rule (edge g58) :=
  labelled_rule g58 g60 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg60) (by exact @boundg1) (by decide) (by decide)

def g63 : Edges 13 := [(2,1), (2,3), (2,4), (5,0), (6,5), (7,6), (8,7), (9,7), (10,0), (10,11), (12,11)]

theorem boundg63 : Universal (edge g63) 15 :=
  combine_pieces g63 g38 g33 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @boundg38) (by exact @boundg33) (by decide) (by decide)

def g58p1 : Rule (edge g58) :=
  labelled_rule g58 g1 g63 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg1) (by exact @boundg63) (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 25 :=
  ScoreSeed.by_scores ([g58p0, g58p1] : List (Rule (edge g58))).get 25 11 14 (by decide) (PortOrder.turn_middle (D:=edge g58) (E:=edge g59) (by decide) middle2 (by decide))

def g64 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g65 : Edges 14 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (9,8), (10,8), (11,0), (11,12), (13,12)]

def g66 : Edges 13 := [(1,0), (3,2), (4,2), (5,0), (6,5), (6,7), (8,7), (9,7), (10,0), (10,11), (12,11)]

def g67 : Edges 10 := [(1,0), (2,0), (3,2), (3,4), (5,4), (6,4), (7,0), (7,8), (9,8)]

def g68 : Edges 3 := [(1,0), (2,0)]

def g69 : Edges 9 := [(1,0), (2,0), (4,3), (5,3), (6,0), (6,7), (8,7)]

def g70 : Edges 6 := [(1,0), (2,0), (3,0), (3,4), (5,4)]

def g71 : Edges 5 := [(1,0), (2,0), (4,3)]

theorem boundg71 : Universal (edge g71) 5 :=
  LeafCertificates.relabel g71 PortPilot.g35 ([1, 2, 3, 4, 0]).get true (by decide) (by decide) (by exact @PortPilot.boundg35) (by decide)

def g70p3 : Rule (edge g70) :=
  labelled_rule g70 g1 g71 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg71) (by decide) (by decide)

theorem boundg70 : Universal (edge g70) 10 :=
  by_window ([g70p3] : List (Rule (edge g70))).get 10 0 5 (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 4 :=
  LeafCertificates.relabel g68 g32 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg32) (by decide)

theorem boundg69 : Universal (edge g69) 10 :=
  combine_pieces g69 g70 g68 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @boundg70) (by exact @boundg68) (by decide) (by decide)

def g67p3 : Rule (edge g67) :=
  labelled_rule g67 g1 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg1) (by exact @boundg69) (by decide) (by decide)

def g72 : Edges 5 := [(1,0), (2,0), (2,3), (4,3)]

theorem boundg72 : Universal (edge g72) 8 :=
  LeafCertificates.relabel g72 PortBatch.g603 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg603) (by decide)

def g67p2 : Rule (edge g67) :=
  labelled_rule g67 g6 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 8 (by exact @boundg6) (by exact @boundg72) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 16 :=
  by_window ([g67p3, g67p2] : List (Rule (edge g67))).get 16 0 8 (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 16 :=
  combine_pieces g66 g67 g68 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @boundg67) (by exact @boundg68) (by decide) (by decide)

def g65p2 : Rule (edge g65) :=
  labelled_rule g65 g1 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg1) (by exact @boundg66) (by decide) (by decide)

def g65p1 : Rule (edge g65) :=
  labelled_rule g65 g6 g19 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    6 12 (by exact @boundg6) (by exact @boundg19) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 24 :=
  by_window ([g65p2, g65p1] : List (Rule (edge g65))).get 24 0 12 (by decide) (by decide)

def g73 : Edges 16 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (9,8), (10,8), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g74 : Edges 14 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (8,9), (8,10), (11,0), (11,12), (13,12)]

def g75 : Edges 13 := [(1,0), (3,2), (4,2), (5,0), (6,5), (7,6), (7,8), (7,9), (10,0), (10,11), (12,11)]

def g76 : Edges 10 := [(1,0), (2,0), (3,2), (4,3), (4,5), (4,6), (7,0), (7,8), (9,8)]

def g77 : Edges 9 := [(1,0), (2,0), (3,2), (4,3), (4,5), (4,6), (8,7)]

def g78 : Edges 7 := [(1,0), (2,0), (3,2), (4,3), (4,5), (4,6)]

def g79 : Edges 6 := [(1,0), (2,0), (3,2)]

theorem boundg79 : Universal (edge g79) 6 :=
  LeafCertificates.relabel g79 PortBatch.g111 ([0, 1, 2, 5, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg111) (by decide)

def g78p4 : Rule (edge g78) :=
  labelled_rule g78 g1 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg79) (by decide) (by decide)

def g80 : Edges 3 := [(0,1), (0,2)]

theorem boundg80 : Universal (edge g80) 4 :=
  LeafCertificates.relabel g80 g68 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg68) (by decide)

def g78p3 : Rule (edge g78) :=
  labelled_rule g78 g80 g68 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg80) (by exact @boundg68) (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 10 :=
  by_window ([g78p4, g78p3] : List (Rule (edge g78))).get 10 0 4 (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 10 :=
  combine_pieces g77 g78 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg78) (by exact @boundg2) (by decide) (by decide)

def g76p7 : Rule (edge g76) :=
  labelled_rule g76 g1 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg1) (by exact @boundg77) (by decide) (by decide)

def g76p2 : Rule (edge g76) :=
  labelled_rule g76 g33 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 8 (by exact @boundg33) (by exact @boundg72) (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 16 :=
  by_window ([g76p7, g76p2] : List (Rule (edge g76))).get 16 0 8 (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 16 :=
  combine_pieces g75 g76 g68 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @boundg76) (by exact @boundg68) (by decide) (by decide)

def g74p2 : Rule (edge g74) :=
  labelled_rule g74 g1 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg1) (by exact @boundg75) (by decide) (by decide)

def g74p6 : Rule (edge g74) :=
  labelled_rule g74 g33 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    6 12 (by exact @boundg33) (by exact @boundg19) (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 24 :=
  by_window ([g74p2, g74p6] : List (Rule (edge g74))).get 24 0 12 (by decide) (by decide)

def g81 : Edges 16 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (8,9), (8,10), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g82 : Edges 14 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (11,12), (13,12)]

def g83 : Edges 13 := [(1,0), (3,2), (4,2), (5,0), (6,5), (7,6), (8,7), (9,7), (10,0), (10,11), (12,11)]

def g84 : Edges 10 := [(1,0), (2,0), (3,2), (4,3), (5,4), (6,4), (7,0), (7,8), (9,8)]

def g85 : Edges 9 := [(1,0), (2,0), (3,2), (4,3), (5,4), (6,4), (8,7)]

def g86 : Edges 7 := [(1,0), (2,0), (3,2), (4,3), (5,4), (6,4)]

def g87 : Edges 4 := [(1,0), (2,0), (3,2)]

theorem boundg87 : Universal (edge g87) 4 :=
  LeafCertificates.relabel g87 PortPilot.g29 ([1, 2, 0, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g86p4 : Rule (edge g86) :=
  labelled_rule g86 g22 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg22) (by exact @boundg87) (by decide) (by decide)

def g86p1 : Rule (edge g86) :=
  labelled_rule g86 g1 g40 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg1) (by exact @boundg40) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 9 :=
  by_window ([g86p4, g86p1] : List (Rule (edge g86))).get 9 0 4 (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 9 :=
  combine_pieces g85 g86 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    9 2 (by exact @boundg86) (by exact @boundg2) (by decide) (by decide)

def g84p7 : Rule (edge g84) :=
  labelled_rule g84 g1 g85 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg1) (by exact @boundg85) (by decide) (by decide)

def g84p2 : Rule (edge g84) :=
  labelled_rule g84 g41 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 8 (by exact @boundg41) (by exact @boundg72) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 16 :=
  by_window ([g84p7, g84p2] : List (Rule (edge g84))).get 16 0 8 (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 16 :=
  combine_pieces g83 g84 g68 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @boundg84) (by exact @boundg68) (by decide) (by decide)

def g82p2 : Rule (edge g82) :=
  labelled_rule g82 g1 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg1) (by exact @boundg83) (by decide) (by decide)

def g82p6 : Rule (edge g82) :=
  labelled_rule g82 g41 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    5 12 (by exact @boundg41) (by exact @boundg19) (by decide) (by decide)

theorem boundg82 : Universal (edge g82) 24 :=
  by_window ([g82p2, g82p6] : List (Rule (edge g82))).get 24 0 12 (by decide) (by decide)

def g88 : Edges 16 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g89 : Edges 14 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (8,9), (8,10), (11,0), (11,12), (13,12)]

def g90 : Edges 13 := [(1,0), (2,1), (5,0), (6,5), (7,6), (7,8), (7,9), (10,0), (10,11), (12,11)]

def g91 : Edges 11 := [(1,0), (2,1), (3,0), (4,3), (5,4), (5,6), (5,7), (8,0), (8,9), (10,9)]

def g92 : Edges 10 := [(1,0), (2,1), (3,0), (4,3), (5,4), (5,6), (5,7), (9,8)]

def g93 : Edges 8 := [(1,0), (2,1), (3,0), (4,3), (5,4), (5,6), (5,7)]

def g94 : Edges 7 := [(1,0), (3,2), (4,3), (4,5), (4,6)]

theorem boundg94 : Universal (edge g94) 7 :=
  LeafCertificates.relabel g94 PortPilot.g86 ([6, 5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg86) (by decide)

def g93p0 : Rule (edge g93) :=
  labelled_rule g93 g94 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg94) (by exact @boundg1) (by decide) (by decide)

def g95 : Edges 4 := [(1,0), (2,1), (3,0)]

theorem boundg95 : Universal (edge g95) 4 :=
  LeafCertificates.relabel g95 g87 ([0, 2, 3, 1]).get false (by decide) (by decide) (by exact @boundg87) (by decide)

def g93p4 : Rule (edge g93) :=
  labelled_rule g93 g80 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg80) (by exact @boundg95) (by decide) (by decide)

def g96 : Edges 3 := [(1,0), (2,1)]

theorem boundg96 : Universal (edge g96) 3 :=
  LeafCertificates.relabel g96 PortPilot.g22 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g93p3 : Rule (edge g93) :=
  labelled_rule g93 g33 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 3 (by exact @boundg33) (by exact @boundg96) (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 10 :=
  by_window ([g93p0, g93p4, g93p3] : List (Rule (edge g93))).get 10 4 0 (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 10 :=
  combine_pieces g92 g93 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    10 2 (by exact @boundg93) (by exact @boundg2) (by decide) (by decide)

def g91p8 : Rule (edge g91) :=
  labelled_rule g91 g1 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg92) (by decide) (by decide)

def g91p3 : Rule (edge g91) :=
  labelled_rule g91 g33 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 8 (by exact @boundg33) (by exact @boundg21) (by decide) (by decide)

theorem boundg91 : Universal (edge g91) 16 :=
  by_window ([g91p8, g91p3] : List (Rule (edge g91))).get 16 0 8 (by decide) (by decide)

theorem boundg90 : Universal (edge g90) 16 :=
  combine_pieces g90 g91 g22 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg91) (by exact @boundg22) (by decide) (by decide)

def g89p3 : Rule (edge g89) :=
  labelled_rule g89 g1 g90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg1) (by exact @boundg90) (by decide) (by decide)

def g89p1 : Rule (edge g89) :=
  labelled_rule g89 g33 g29 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    6 13 (by exact @boundg33) (by exact @boundg29) (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 26 :=
  by_window ([g89p3, g89p1] : List (Rule (edge g89))).get 26 0 13 (by decide) (by decide)

def g97 : Edges 16 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (8,9), (8,10), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g98 : Edges 14 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (11,12), (13,12)]

def g99 : Edges 14 := [(0,1), (0,6), (0,11), (1,2), (2,3), (4,3), (5,3), (6,7), (7,8), (8,9), (8,10), (12,11), (12,13)]

noncomputable def middle3grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g99) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g99) middle3grade 24 11 13 {8}
    [(7,8,false,0), (6,7,false,0), (0,6,false,0), (1,0,true,0), (11,0,true,0), (2,1,true,0), (12,11,false,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (13,12,true,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g99) (edge g23) middle3grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g100 : Edges 13 := [(1,0), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7), (10,11), (12,11)]

theorem boundg100 : Universal (edge g100) 14 :=
  combine_pieces g100 g31 g61 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    7 9 (by exact @boundg31) (by exact @boundg61) (by decide) (by decide)

def g98p0 : Rule (edge g98) :=
  labelled_rule g98 g100 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg100) (by exact @boundg1) (by decide) (by decide)

def g101 : Edges 13 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (12,11)]

def g102 : Edges 11 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8)]

def g103 : Edges 10 := [(1,0), (2,1), (5,0), (6,5), (7,6), (8,7), (9,7)]

def g104 : Edges 8 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,5), (7,5)]

def g105 : Edges 5 := [(1,0), (2,1), (3,0), (4,3)]

theorem boundg105 : Universal (edge g105) 5 :=
  LeafCertificates.relabel g105 PortPilot.g27 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg27) (by decide)

def g104p5 : Rule (edge g104) :=
  labelled_rule g104 g22 g105 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg22) (by exact @boundg105) (by decide) (by decide)

def g106 : Edges 7 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,5)]

def g107 : Edges 5 := [(1,0), (2,1), (3,2), (4,3)]

theorem boundg107 : Universal (edge g107) 5 :=
  LeafCertificates.relabel g107 PortBatch.g585 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg585) (by decide)

def g106p1 : Rule (edge g106) :=
  labelled_rule g106 g23 g107 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg23) (by exact @boundg107) (by decide) (by decide)

def g106p3 : Rule (edge g106) :=
  labelled_rule g106 g96 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 3 (by exact @boundg96) (by exact @boundg96) (by decide) (by decide)

def g106p4 : Rule (edge g106) :=
  labelled_rule g106 g2 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg2) (by exact @boundg95) (by decide) (by decide)

theorem boundg106 : Universal (edge g106) 7 :=
  by_window ([g106p1, g106p3, g106p4] : List (Rule (edge g106))).get 7 1 3 (by decide) (by decide)

def g104p6 : Rule (edge g104) :=
  labelled_rule g104 g1 g106 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg106) (by decide) (by decide)

def g104p4 : Rule (edge g104) :=
  labelled_rule g104 g68 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg68) (by exact @boundg95) (by decide) (by decide)

theorem boundg104 : Universal (edge g104) 9 :=
  by_window ([g104p5, g104p6, g104p4] : List (Rule (edge g104))).get 9 0 4 (by decide) (by decide)

theorem boundg103 : Universal (edge g103) 10 :=
  combine_pieces g103 g104 g22 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 2 (by exact @boundg104) (by exact @boundg22) (by decide) (by decide)

def g102p3 : Rule (edge g102) :=
  labelled_rule g102 g1 g103 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg103) (by decide) (by decide)

def g102p1 : Rule (edge g102) :=
  labelled_rule g102 g33 g40 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 7 (by exact @boundg33) (by exact @boundg40) (by decide) (by decide)

def g102p2 : Rule (edge g102) :=
  labelled_rule g102 g80 g86 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 9 (by exact @boundg80) (by exact @boundg86) (by decide) (by decide)

def g108 : Edges 6 := [(1,0), (2,1), (3,2), (3,4), (3,5)]

def g109 : Edges 5 := [(1,0), (2,1), (3,2), (3,4)]

theorem boundg109 : Universal (edge g109) 5 :=
  PortSmall.certified g109 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([2, 1, 0, 3, 4]).get, ([2, 4, 3, 0, 1]).get, ([4, 2, 1, 0, 3]).get] (by decide) (by decide) (by decide)

def g108p4 : Rule (edge g108) :=
  labelled_rule g108 g109 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg109) (by exact @boundg1) (by decide) (by decide)

def g108p2 : Rule (edge g108) :=
  labelled_rule g108 g80 g2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 2 (by exact @boundg80) (by exact @boundg2) (by decide) (by decide)

theorem boundg108 : Universal (edge g108) 8 :=
  by_window ([g108p4, g108p2] : List (Rule (edge g108))).get 8 4 0 (by decide) (by decide)

def g102p6 : Rule (edge g102) :=
  labelled_rule g102 g41 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 8 (by exact @boundg41) (by exact @boundg108) (by decide) (by decide)

theorem boundg102 : Universal (edge g102) 14 :=
  by_window ([g102p3, g102p1, g102p2, g102p6] : List (Rule (edge g102))).get 14 0 7 (by decide) (by decide)

theorem boundg101 : Universal (edge g101) 14 :=
  combine_pieces g101 g102 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1]).get
    14 2 (by exact @boundg102) (by exact @boundg2) (by decide) (by decide)

def g98p11 : Rule (edge g98) :=
  labelled_rule g98 g1 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg1) (by exact @boundg101) (by decide) (by decide)

def g98p1 : Rule (edge g98) :=
  labelled_rule g98 g33 g38 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    6 13 (by exact @boundg33) (by exact @boundg38) (by decide) (by decide)

theorem boundg98 : Universal (edge g98) 24 :=
  ScoreSeed.by_scores ([g98p0, g98p11, g98p1] : List (Rule (edge g98))).get 24 10 12 (by decide) (PortOrder.turn_middle (D:=edge g98) (E:=edge g99) (by decide) middle3 (by decide))

def g110 : Edges 16 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g111 : Edges 14 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (7,8), (9,8), (10,8), (11,0), (12,11), (13,11)]

def g112 : Edges 14 := [(0,1), (0,6), (0,11), (2,1), (3,2), (3,4), (3,5), (7,6), (8,7), (8,9), (8,10), (11,12), (11,13)]

noncomputable def middle4grade : Fin 14 → ℕ := ([0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g112) 26 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g112) middle4grade 26 11 13 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,true,0), (0,1,false,0), (6,0,true,0), (11,0,true,0), (7,6,false,0), (12,11,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (13,11,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g112) (edge g23) middle4grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g113 : Edges 13 := [(0,1), (1,2), (3,2), (4,2), (5,6), (6,7), (8,7), (9,7), (11,10), (12,10)]

def g114 : Edges 5 := [(0,1), (1,2), (3,2), (4,2)]

def g115 : Edges 8 := [(0,1), (1,2), (3,2), (4,2), (6,5), (7,5)]

theorem boundg114 : Universal (edge g114) 7 :=
  LeafCertificates.relabel g114 g31 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg31) (by decide)

theorem boundg115 : Universal (edge g115) 9 :=
  combine_pieces g115 g114 g68 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    7 4 (by exact @boundg114) (by exact @boundg68) (by decide) (by decide)

theorem boundg113 : Universal (edge g113) 14 :=
  combine_pieces g113 g114 g115 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    7 9 (by exact @boundg114) (by exact @boundg115) (by decide) (by decide)

def g111p0 : Rule (edge g111) :=
  labelled_rule g111 g113 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg113) (by exact @boundg1) (by decide) (by decide)

def g116 : Edges 13 := [(1,2), (3,2), (4,2), (5,0), (5,6), (6,7), (8,7), (9,7), (10,0), (11,10), (12,10)]

def g117 : Edges 9 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6)]

def g118 : Edges 8 := [(1,0), (1,2), (5,0), (6,5), (7,5)]

def g119 : Edges 6 := [(1,0), (1,2), (3,0), (4,3), (5,3)]

def g120 : Edges 5 := [(2,0), (3,2), (4,2)]

theorem boundg120 : Universal (edge g120) 5 :=
  LeafCertificates.relabel g120 PortBatch.g350 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

def g119p1 : Rule (edge g119) :=
  labelled_rule g119 g1 g120 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg120) (by decide) (by decide)

def g121 : Edges 3 := [(1,0), (1,2)]

theorem boundg121 : Universal (edge g121) 4 :=
  LeafCertificates.relabel g121 g80 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg80) (by decide)

def g119p3 : Rule (edge g119) :=
  labelled_rule g119 g22 g121 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg22) (by exact @boundg121) (by decide) (by decide)

theorem boundg119 : Universal (edge g119) 8 :=
  by_window ([g119p1, g119p3] : List (Rule (edge g119))).get 8 0 4 (by decide) (by decide)

theorem boundg118 : Universal (edge g118) 8 :=
  combine_pieces g118 g119 g22 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg119) (by exact @boundg22) (by decide) (by decide)

def g117p3 : Rule (edge g117) :=
  labelled_rule g117 g118 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg118) (by exact @boundg1) (by decide) (by decide)

def g122 : Edges 5 := [(1,0), (2,0), (3,2), (4,2)]

theorem boundg122 : Universal (edge g122) 5 :=
  LeafCertificates.relabel g122 PortBatch.g358 ([1, 2, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

def g117p2 : Rule (edge g117) :=
  labelled_rule g117 g122 g68 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4]).get
    5 4 (by exact @boundg122) (by exact @boundg68) (by decide) (by decide)

theorem boundg117 : Universal (edge g117) 12 :=
  by_window ([g117p3, g117p2] : List (Rule (edge g117))).get 12 5 0 (by decide) (by decide)

theorem boundg116 : Universal (edge g116) 15 :=
  combine_pieces g116 g117 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @boundg117) (by exact @boundg6) (by decide) (by decide)

def g111p1 : Rule (edge g111) :=
  labelled_rule g111 g1 g116 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg1) (by exact @boundg116) (by decide) (by decide)

theorem boundg111 : Universal (edge g111) 26 :=
  ScoreSeed.by_scores ([g111p0, g111p1] : List (Rule (edge g111))).get 26 12 14 (by decide) (PortOrder.turn_middle (D:=edge g111) (E:=edge g112) (by decide) middle4 (by decide))

def g123 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (7,8), (9,8), (10,8), (11,0), (12,11), (13,12), (14,11), (15,11)]

def g124 : Edges 14 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (8,10), (11,0), (12,11), (13,11)]

def g125 : Edges 14 := [(0,1), (0,6), (0,11), (2,1), (3,2), (3,4), (3,5), (7,6), (7,8), (9,8), (10,8), (11,12), (11,13)]

noncomputable def middle5grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g125) 25 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g125) middle5grade 25 10 13 {11}
    [(0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (4,3,true,0), (5,3,true,0), (9,8,false,0), (10,8,false,0), (12,11,true,0), (13,11,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g125) (edge g23) middle5grade {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g126 : Edges 13 := [(0,1), (1,2), (3,2), (4,2), (5,6), (7,6), (7,8), (7,9), (11,10), (12,10)]

theorem boundg126 : Universal (edge g126) 14 :=
  combine_pieces g126 g45 g115 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7]).get
    8 9 (by exact @boundg45) (by exact @boundg115) (by decide) (by decide)

def g124p0 : Rule (edge g124) :=
  labelled_rule g124 g126 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg126) (by exact @boundg1) (by decide) (by decide)

def g127 : Edges 13 := [(1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (7,8), (7,9), (10,0), (11,10), (12,10)]

def g128 : Edges 9 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6)]

def g129 : Edges 9 := [(0,1), (0,6), (2,1), (2,3), (4,3), (5,3), (6,7), (6,8)]

noncomputable def middle6grade : Fin 9 → ℕ := ([0, 0, 0, 0, 0, 0, 7, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g129) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g129) middle6grade 14 6 7 {6}
    [(0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (7,6,true,0), (8,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g129) (edge g23) middle6grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g130 : Edges 8 := [(1,0), (2,3), (2,4), (5,0), (6,5), (7,5)]

theorem boundg130 : Universal (edge g130) 8 :=
  combine_pieces g130 g80 g122 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inr 2, .inr 3, .inr 4]).get
    4 5 (by exact @boundg80) (by exact @boundg122) (by decide) (by decide)

def g128p2 : Rule (edge g128) :=
  labelled_rule g128 g130 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg130) (by exact @boundg1) (by decide) (by decide)

def g128p3 : Rule (edge g128) :=
  labelled_rule g128 g1 g118 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg118) (by decide) (by decide)

theorem boundg128 : Universal (edge g128) 14 :=
  ScoreSeed.by_scores ([g128p2, g128p3] : List (Rule (edge g128))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge g128) (E:=edge g129) (by decide) middle6 (by decide))

theorem boundg127 : Universal (edge g127) 15 :=
  combine_pieces g127 g128 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @boundg128) (by exact @boundg6) (by decide) (by decide)

def g124p1 : Rule (edge g124) :=
  labelled_rule g124 g1 g127 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg1) (by exact @boundg127) (by decide) (by decide)

theorem boundg124 : Universal (edge g124) 25 :=
  ScoreSeed.by_scores ([g124p0, g124p1] : List (Rule (edge g124))).get 25 11 14 (by decide) (PortOrder.turn_middle (D:=edge g124) (E:=edge g125) (by decide) middle5 (by decide))

def g131 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (8,10), (11,0), (12,11), (13,12), (14,11), (15,11)]

def g132 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (8,10), (11,0), (12,11), (13,11)]

def g133 : Edges 14 := [(0,1), (0,6), (0,11), (2,1), (2,3), (4,3), (5,3), (7,6), (7,8), (9,8), (10,8), (11,12), (11,13)]

noncomputable def middle7grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g133) 25 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g133) middle7grade 25 10 13 {11}
    [(0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (10,8,false,0), (12,11,true,0), (13,11,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g133) (edge g23) middle7grade {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g134 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (5,6), (7,6), (7,8), (7,9), (11,10), (12,10)]

theorem boundg134 : Universal (edge g134) 14 :=
  LeafCertificates.relabel g134 g44 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12]).get false (by decide) (by decide) (by exact @boundg44) (by decide)

def g132p0 : Rule (edge g132) :=
  labelled_rule g132 g134 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg134) (by exact @boundg1) (by decide) (by decide)

def g135 : Edges 13 := [(2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8), (7,9), (10,0), (11,10), (12,10)]

theorem boundg135 : Universal (edge g135) 15 :=
  combine_pieces g135 g128 g33 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @boundg128) (by exact @boundg33) (by decide) (by decide)

def g132p1 : Rule (edge g132) :=
  labelled_rule g132 g1 g135 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg1) (by exact @boundg135) (by decide) (by decide)

theorem boundg132 : Universal (edge g132) 25 :=
  ScoreSeed.by_scores ([g132p0, g132p1] : List (Rule (edge g132))).get 25 11 14 (by decide) (PortOrder.turn_middle (D:=edge g132) (E:=edge g133) (by decide) middle7 (by decide))

def g136 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (8,10), (11,0), (12,11), (13,12), (14,11), (15,11)]

def g137 : Edges 14 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12)]

def g138 : Edges 4 := [(1,0), (1,2), (3,0)]

def g139 : Edges 8 := [(0,1), (1,2), (3,2), (4,2), (5,6), (7,6)]

theorem boundg138 : Universal (edge g138) 4 :=
  LeafCertificates.relabel g138 g8 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @boundg8) (by decide)

theorem boundg139 : Universal (edge g139) 9 :=
  LeafCertificates.relabel g139 g115 ([0, 1, 2, 3, 4, 6, 5, 7]).get false (by decide) (by decide) (by exact @boundg115) (by decide)

noncomputable def a6roles : Fin 14 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 8 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g137) :=
  PortOrder.labelled g137 (PortOrder.four 0 4 8 0) (PortOrder.four 0 4 9 0) (PortOrder.four 0 12 9 0)
    (PortOrder.forests g1 g138 g139 g1) (PortOrder.four_bounds g1 g138 g139 g1 (by exact @boundg1) (by exact @boundg138) (by exact @boundg139) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g137.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g138 g139 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg137 : Universal (edge g137) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g137))).get ([a6] : List (PortOrder.Rule (edge g137))).get 26 13 (by decide) (by decide) (by decide)

def g140 : Edges 13 := [(1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11)]

def g141 : Edges 9 := [(1,0), (1,2), (3,2), (3,4), (5,2), (6,0), (6,7), (8,7)]

def g142 : Edges 8 := [(2,1), (2,3), (4,1), (5,0), (5,6), (7,6)]

theorem boundg142 : Universal (edge g142) 8 :=
  combine_pieces g142 g8 g138 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @boundg8) (by exact @boundg138) (by decide) (by decide)

def g141p1 : Rule (edge g141) :=
  labelled_rule g141 g1 g142 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg142) (by decide) (by decide)

theorem boundg141 : Universal (edge g141) 16 :=
  by_window ([g141p1] : List (Rule (edge g141))).get 16 0 8 (by decide) (by decide)

theorem boundg140 : Universal (edge g140) 16 :=
  combine_pieces g140 g141 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 6 (by exact @boundg141) (by exact @boundg6) (by decide) (by decide)

def g143 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g144 : Edges 14 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,0), (9,10), (11,10), (12,11), (13,10)]

def g145 : Edges 10 := [(0,1), (1,2), (3,2), (4,2), (5,6), (7,6), (8,7), (9,6)]

theorem boundg145 : Universal (edge g145) 12 :=
  LeafCertificates.relabel g145 g3 ([0, 1, 2, 3, 4, 8, 7, 6, 5, 9]).get false (by decide) (by decide) (by exact @boundg3) (by decide)

noncomputable def a7roles : Fin 14 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g144) :=
  PortOrder.labelled g144 (PortOrder.four 0 2 10 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 12 12 0)
    (PortOrder.forests g1 g2 g145 g1) (PortOrder.four_bounds g1 g2 g145 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg145) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g144.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g145 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg144 : Universal (edge g144) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g144))).get ([a7] : List (PortOrder.Rule (edge g144))).get 26 13 (by decide) (by decide) (by decide)

def g146 : Edges 13 := [(1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (8,9), (10,9), (11,10), (12,9)]

def g147 : Edges 9 := [(1,0), (1,2), (3,2), (4,0), (4,5), (6,5), (7,6), (8,5)]

noncomputable def middle8grade : Fin 9 → ℕ := ([0, 0, 0, 0, 0, 7, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g147) 15 7 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g147) middle8grade 15 7 7 {5}
    [(4,5,false,0), (6,5,false,0), (8,5,false,0), (0,4,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (7,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g147) (edge g23) middle8grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g148 : Edges 8 := [(2,1), (3,0), (3,4), (5,4), (6,5), (7,4)]

def g149 : Edges 6 := [(1,0), (1,2), (3,2), (4,3), (5,2)]

theorem boundg149 : Universal (edge g149) 8 :=
  LeafCertificates.relabel g149 PortBatch.g586 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg586) (by decide)

theorem boundg148 : Universal (edge g148) 8 :=
  combine_pieces g148 g149 g2 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg149) (by exact @boundg2) (by decide) (by decide)

def g147p1 : Rule (edge g147) :=
  labelled_rule g147 g1 g148 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg148) (by decide) (by decide)

def g150 : Edges 8 := [(1,0), (1,2), (3,2), (4,0), (6,5)]

def g151 : Edges 5 := [(1,0), (1,2), (3,2), (4,0)]

def g152 : Edges 3 := [(1,0)]

theorem boundg151 : Universal (edge g151) 8 :=
  LeafCertificates.relabel g151 g72 ([0, 2, 3, 4, 1]).get false (by decide) (by decide) (by exact @boundg72) (by decide)

theorem boundg152 : Universal (edge g152) 3 :=
  LeafCertificates.relabel g152 PortBatch.g117 ([2, 0, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

theorem boundg150 : Universal (edge g150) 8 :=
  combine_pieces g150 g151 g152 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    8 3 (by exact @boundg151) (by exact @boundg152) (by decide) (by decide)

def g147p5 : Rule (edge g147) :=
  labelled_rule g147 g150 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg150) (by exact @boundg1) (by decide) (by decide)

theorem boundg147 : Universal (edge g147) 15 :=
  ScoreSeed.by_scores ([g147p1, g147p5] : List (Rule (edge g147))).get 15 7 7 (by decide) middle8

theorem boundg146 : Universal (edge g146) 15 :=
  combine_pieces g146 g147 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 6 (by exact @boundg147) (by exact @boundg6) (by decide) (by decide)

def g153 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g154 : Edges 14 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (11,12), (13,12)]

theorem boundg154 : Universal (edge g154) 26 :=
  LeafCertificates.relabel g154 g144 ([0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg144) (by decide)

def g155 : Edges 13 := [(1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,7), (9,6), (10,0), (10,11), (12,11)]

theorem boundg155 : Universal (edge g155) 15 :=
  LeafCertificates.relabel g155 g146 ([0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg146) (by decide)

def g156 : Edges 14 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,0), (10,9), (10,11), (10,13), (12,11)]

def g157 : Edges 10 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (6,9), (8,7)]

theorem boundg157 : Universal (edge g157) 12 :=
  LeafCertificates.relabel g157 g11 ([0, 1, 2, 3, 4, 8, 7, 6, 5, 9]).get false (by decide) (by decide) (by exact @boundg11) (by decide)

noncomputable def a8roles : Fin 14 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g156) :=
  PortOrder.labelled g156 (PortOrder.four 0 2 10 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 12 12 0)
    (PortOrder.forests g1 g2 g157 g1) (PortOrder.four_bounds g1 g2 g157 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg157) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g156.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g157 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg156 : Universal (edge g156) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g156))).get ([a8] : List (PortOrder.Rule (edge g156))).get 26 13 (by decide) (by decide) (by decide)

def g158 : Edges 13 := [(1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (9,8), (9,10), (9,12), (11,10)]

def g159 : Edges 9 := [(1,0), (1,2), (3,2), (4,0), (5,4), (5,6), (5,8), (7,6)]

def g160 : Edges 8 := [(2,1), (3,0), (4,3), (4,5), (4,7), (6,5)]

theorem boundg160 : Universal (edge g160) 8 :=
  LeafCertificates.relabel g160 g148 ([6, 2, 1, 5, 4, 3, 0, 7]).get true (by decide) (by decide) (by exact @boundg148) (by decide)

def g159p1 : Rule (edge g159) :=
  labelled_rule g159 g1 g160 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg160) (by decide) (by decide)

def g161 : Edges 4 := [(0,1), (0,3), (2,1)]

theorem boundg161 : Universal (edge g161) 4 :=
  LeafCertificates.relabel g161 g138 ([1, 0, 3, 2]).get false (by decide) (by decide) (by exact @boundg138) (by decide)

def g159p4 : Rule (edge g159) :=
  labelled_rule g159 g161 g8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @boundg161) (by exact @boundg8) (by decide) (by decide)

theorem boundg159 : Universal (edge g159) 12 :=
  by_window ([g159p1, g159p4] : List (Rule (edge g159))).get 12 0 4 (by decide) (by decide)

theorem boundg158 : Universal (edge g158) 15 :=
  combine_pieces g158 g159 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @boundg159) (by exact @boundg6) (by decide) (by decide)

def g162 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (12,13), (12,15), (14,13)]

def g163 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12)]

noncomputable def a9roles : Fin 14 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 8 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g163) :=
  PortOrder.labelled g163 (PortOrder.four 0 4 8 0) (PortOrder.four 0 4 9 0) (PortOrder.four 0 12 9 0)
    (PortOrder.forests g1 g138 g46 g1) (PortOrder.four_bounds g1 g138 g46 g1 (by exact @boundg1) (by exact @boundg138) (by exact @boundg46) (by exact @boundg1))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g163.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g138 g46 g1) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg163 : Universal (edge g163) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g163))).get ([a9] : List (PortOrder.Rule (edge g163))).get 26 13 (by decide) (by decide) (by decide)

def g164 : Edges 13 := [(2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11)]

theorem boundg164 : Universal (edge g164) 16 :=
  combine_pieces g164 g141 g33 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 6 (by exact @boundg141) (by exact @boundg33) (by decide) (by decide)

def g165 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g166 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,0), (9,10), (11,10), (12,11), (13,10)]

def g167 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (5,6), (7,6), (8,7), (9,6)]

theorem boundg167 : Universal (edge g167) 12 :=
  LeafCertificates.relabel g167 g157 ([8, 7, 6, 5, 9, 3, 2, 1, 0, 4]).get false (by decide) (by decide) (by exact @boundg157) (by decide)

noncomputable def a10roles : Fin 14 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g166) :=
  PortOrder.labelled g166 (PortOrder.four 0 2 10 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 12 12 0)
    (PortOrder.forests g1 g2 g167 g1) (PortOrder.four_bounds g1 g2 g167 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg167) (by exact @boundg1))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g166.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g167 g1) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg166 : Universal (edge g166) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g166))).get ([a10] : List (PortOrder.Rule (edge g166))).get 26 13 (by decide) (by decide) (by decide)

def g168 : Edges 13 := [(2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (10,9), (11,10), (12,9)]

theorem boundg168 : Universal (edge g168) 15 :=
  combine_pieces g168 g147 g33 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 6 (by exact @boundg147) (by exact @boundg33) (by decide) (by decide)

def g169 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g170 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (11,12), (13,12)]

theorem boundg170 : Universal (edge g170) 26 :=
  LeafCertificates.relabel g170 g166 ([0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg166) (by decide)

def g171 : Edges 13 := [(2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,7), (9,6), (10,0), (10,11), (12,11)]

theorem boundg171 : Universal (edge g171) 15 :=
  LeafCertificates.relabel g171 g168 ([0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg168) (by decide)

def g172 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,0), (10,9), (10,11), (10,13), (12,11)]

noncomputable def middle9grade : Fin 14 → ℕ := ([0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g172) 26 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g172) middle9grade 26 12 14 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (9,0,false,0), (7,6,true,0), (10,9,false,0), (8,7,false,0), (11,10,true,0), (12,11,false,0), (13,10,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g172) (edge g23) middle9grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g173 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (5,6), (7,6), (9,8), (9,10), (9,12), (11,10)]

theorem boundg173 : Universal (edge g173) 14 :=
  LeafCertificates.relabel g173 g134 ([0, 1, 2, 3, 4, 11, 10, 12, 8, 7, 6, 5, 9]).get false (by decide) (by decide) (by exact @boundg134) (by decide)

def g172p0 : Rule (edge g172) :=
  labelled_rule g172 g173 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg173) (by exact @boundg1) (by decide) (by decide)

def g174 : Edges 13 := [(2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (9,8), (9,10), (9,12), (11,10)]

theorem boundg174 : Universal (edge g174) 15 :=
  combine_pieces g174 g159 g33 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @boundg159) (by exact @boundg33) (by decide) (by decide)

def g172p1 : Rule (edge g172) :=
  labelled_rule g172 g1 g174 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg1) (by exact @boundg174) (by decide) (by decide)

theorem boundg172 : Universal (edge g172) 26 :=
  ScoreSeed.by_scores ([g172p0, g172p1] : List (Rule (edge g172))).get 26 12 14 (by decide) middle9

def g175 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (12,13), (12,15), (14,13)]

def g176 : Edges 14 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,0), (10,9), (11,10), (12,10), (13,10)]

def g177 : Edges 14 := [(0,1), (0,6), (0,9), (2,1), (3,2), (3,4), (3,5), (7,6), (7,8), (9,10), (10,11), (10,12), (10,13)]

noncomputable def middle10grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g177) 25 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g177) middle10grade 25 10 13 {10}
    [(9,10,false,0), (0,9,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (4,3,true,0), (5,3,true,0), (11,10,true,0), (12,10,true,0), (13,10,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g177) (edge g23) middle10grade {10} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g178 : Edges 13 := [(0,1), (1,2), (3,2), (4,2), (5,6), (7,6), (9,8), (10,9), (11,9), (12,9)]

def g179 : Edges 8 := [(0,1), (2,1), (4,3), (5,4), (6,4), (7,4)]

def g180 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg180 : Universal (edge g180) 7 :=
  LeafCertificates.relabel g180 PortPilot.g3 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

theorem boundg179 : Universal (edge g179) 9 :=
  combine_pieces g179 g180 g32 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg180) (by exact @boundg32) (by decide) (by decide)

theorem boundg178 : Universal (edge g178) 14 :=
  combine_pieces g178 g114 g179 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    7 9 (by exact @boundg114) (by exact @boundg179) (by decide) (by decide)

def g176p0 : Rule (edge g176) :=
  labelled_rule g176 g178 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg178) (by exact @boundg1) (by decide) (by decide)

def g181 : Edges 13 := [(1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (9,8), (10,9), (11,9), (12,9)]

def g182 : Edges 9 := [(1,0), (1,2), (3,2), (4,0), (5,4), (6,5), (7,5), (8,5)]

def g182p0 : Rule (edge g182) :=
  labelled_rule g182 g179 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @boundg179) (by exact @boundg1) (by decide) (by decide)

def g183 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg183 : Universal (edge g183) 6 :=
  LeafCertificates.relabel g183 g33 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg33) (by decide)

def g182p4 : Rule (edge g182) :=
  labelled_rule g182 g183 g8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg183) (by exact @boundg8) (by decide) (by decide)

theorem boundg182 : Universal (edge g182) 13 :=
  by_window ([g182p0, g182p4] : List (Rule (edge g182))).get 13 6 0 (by decide) (by decide)

theorem boundg181 : Universal (edge g181) 15 :=
  combine_pieces g181 g182 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @boundg182) (by exact @boundg6) (by decide) (by decide)

def g176p1 : Rule (edge g176) :=
  labelled_rule g176 g1 g181 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg1) (by exact @boundg181) (by decide) (by decide)

theorem boundg176 : Universal (edge g176) 25 :=
  ScoreSeed.by_scores ([g176p0, g176p1] : List (Rule (edge g176))).get 25 11 14 (by decide) (PortOrder.turn_middle (D:=edge g176) (E:=edge g177) (by decide) middle10 (by decide))

def g184 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (13,12), (14,12), (15,12)]

def g185 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,0), (10,9), (11,10), (12,10), (13,10)]

def g186 : Edges 14 := [(0,1), (0,6), (0,9), (2,1), (2,3), (4,3), (5,3), (7,6), (7,8), (9,10), (10,11), (10,12), (10,13)]

noncomputable def middle11grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g186) 24 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g186) middle11grade 24 9 13 {10}
    [(9,10,false,0), (0,9,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (11,10,true,0), (12,10,true,0), (13,10,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g186) (edge g23) middle11grade {10} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g187 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (5,6), (7,6), (9,8), (10,9), (11,9), (12,9)]

theorem boundg187 : Universal (edge g187) 14 :=
  combine_pieces g187 g45 g179 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    8 9 (by exact @boundg45) (by exact @boundg179) (by decide) (by decide)

def g185p0 : Rule (edge g185) :=
  labelled_rule g185 g187 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg187) (by exact @boundg1) (by decide) (by decide)

def g188 : Edges 13 := [(2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (9,8), (10,9), (11,9), (12,9)]

theorem boundg188 : Universal (edge g188) 15 :=
  combine_pieces g188 g182 g33 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @boundg182) (by exact @boundg33) (by decide) (by decide)

def g185p1 : Rule (edge g185) :=
  labelled_rule g185 g1 g188 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg1) (by exact @boundg188) (by decide) (by decide)

theorem boundg185 : Universal (edge g185) 24 :=
  ScoreSeed.by_scores ([g185p0, g185p1] : List (Rule (edge g185))).get 24 10 14 (by decide) (PortOrder.turn_middle (D:=edge g185) (E:=edge g186) (by decide) middle11 (by decide))

def g189 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (13,12), (14,12), (15,12)]

def g190 : Edges 14 := [(0,9), (1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (2,8), (3,2), (9,10), (9,11), (9,12), (9,13)]

def g191 : Edges 8 := [(0,3), (1,0), (3,4), (3,5), (3,6), (3,7)]

def g192 : Edges 5 := []

theorem boundg191 : Universal (edge g191) 10 :=
  LeafCertificates.relabel g191 PortBatch.g297 ([0, 6, 7, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg297) (by decide)

theorem boundg192 : Universal (edge g192) 5 :=
  linear g192 ([0, 1, 2, 3, 4]).get (by decide) (by decide)

def g190p2 : Rule (edge g190) :=
  labelled_rule g190 g191 g192 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 5 (by exact @boundg191) (by exact @boundg192) (by decide) (by decide)

def g193 : Edges 13 := [(0,9), (1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (2,8), (3,2), (9,10), (9,11), (9,12)]

def g194 : Edges 7 := [(0,3), (1,0), (3,4), (3,5), (3,6)]

theorem boundg194 : Universal (edge g194) 8 :=
  LeafCertificates.relabel g194 PortBatch.g304 ([0, 5, 6, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

def g193p2 : Rule (edge g193) :=
  labelled_rule g193 g194 g192 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 5 (by exact @boundg194) (by exact @boundg192) (by decide) (by decide)

def g195 : Edges 9 := [(1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (2,8), (3,2)]

def g196 : Edges 3 := []

def g195p2 : Rule (edge g195) :=
  labelled_rule g195 g152 g192 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg152) (by exact @boundg192) (by decide) (by decide)

def g197 : Edges 8 := [(1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]

def g198 : Edges 7 := [(0,2), (0,3), (0,4), (0,5), (0,6), (1,0)]

def g198p0 : Rule (edge g198) :=
  labelled_rule g198 g23 g192 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg23) (by exact @boundg192) (by decide) (by decide)

theorem boundg198 : Universal (edge g198) 11 :=
  by_window ([g198p0] : List (Rule (edge g198))).get 11 1 5 (by decide) (by decide)

theorem boundg197 : Universal (edge g197) 11 :=
  combine_pieces g197 g198 g23 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 1 (by exact @boundg198) (by exact @boundg23) (by decide) (by decide)

def g195p1 : Rule (edge g195) :=
  labelled_rule g195 g1 g197 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg1) (by exact @boundg197) (by decide) (by decide)

theorem boundg195 : Universal (edge g195) 14 :=
  by_window ([g195p2, g195p1] : List (Rule (edge g195))).get 14 0 5 (by decide) (by decide)

theorem boundg196 : Universal (edge g196) 3 :=
  LeafCertificates.relabel g196 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g193p9 : Rule (edge g193) :=
  labelled_rule g193 g195 g196 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    14 3 (by exact @boundg195) (by exact @boundg196) (by decide) (by decide)

theorem boundg193 : Universal (edge g193) 21 :=
  by_window ([g193p2, g193p9] : List (Rule (edge g193))).get 21 8 3 (by decide) (by decide)

def g190p10 : Rule (edge g190) :=
  labelled_rule g190 g193 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inr ()), .inl 10, .inl 11, .inl 12]).get
    21 0 (by exact @boundg193) (by exact @boundg1) (by decide) (by decide)

def g199 : Edges 4 := []

theorem boundg199 : Universal (edge g199) 4 :=
  LeafCertificates.relabel g199 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

def g190p9 : Rule (edge g190) :=
  labelled_rule g190 g195 g199 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    14 4 (by exact @boundg195) (by exact @boundg199) (by decide) (by decide)

theorem boundg190 : Universal (edge g190) 25 :=
  by_window ([g190p2, g190p10, g190p9] : List (Rule (edge g190))).get 25 10 0 (by decide) (by decide)

def g200 : Edges 13 := [(0,8), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (8,9), (8,10), (8,11), (8,12)]

def g201 : Edges 6 := [(0,1), (1,2), (1,3), (1,4), (1,5)]

theorem boundg201 : Universal (edge g201) 9 :=
  LeafCertificates.relabel g201 PortBatch.g290 ([5, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

theorem boundg200 : Universal (edge g200) 16 :=
  combine_pieces g200 g198 g201 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    11 9 (by exact @boundg198) (by exact @boundg201) (by decide) (by decide)

def g202 : Edges 16 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (10,11), (12,9), (13,9), (14,9), (15,9)]

def g203 : Edges 14 := [(0,9), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (9,10), (9,11), (9,12), (9,13)]

def g204 : Edges 7 := [(0,2), (1,0), (2,3), (2,4), (2,5), (2,6)]

def g205 : Edges 6 := []

theorem boundg204 : Universal (edge g204) 10 :=
  LeafCertificates.relabel g204 PortBatch.g298 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg298) (by decide)

theorem boundg205 : Universal (edge g205) 6 :=
  LeafCertificates.relabel g205 PortBatch.g640 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg640) (by decide)

def g203p2 : Rule (edge g203) :=
  labelled_rule g203 g204 g205 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg204) (by exact @boundg205) (by decide) (by decide)

def g206 : Edges 13 := [(0,9), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (9,10), (9,11), (9,12)]

def g207 : Edges 6 := [(0,2), (1,0), (2,3), (2,4), (2,5)]

theorem boundg207 : Universal (edge g207) 8 :=
  LeafCertificates.relabel g207 PortBatch.g119 ([0, 5, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

def g206p2 : Rule (edge g206) :=
  labelled_rule g206 g207 g205 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg207) (by exact @boundg205) (by decide) (by decide)

def g208 : Edges 9 := [(1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8)]

def g208p2 : Rule (edge g208) :=
  labelled_rule g208 g2 g205 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @boundg2) (by exact @boundg205) (by decide) (by decide)

def g209 : Edges 8 := [(1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]

def g210 : Edges 7 := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6)]

def g210p0 : Rule (edge g210) :=
  labelled_rule g210 g1 g205 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg205) (by decide) (by decide)

theorem boundg210 : Universal (edge g210) 12 :=
  by_window ([g210p0] : List (Rule (edge g210))).get 12 0 6 (by decide) (by decide)

theorem boundg209 : Universal (edge g209) 12 :=
  combine_pieces g209 g210 g23 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 1 (by exact @boundg210) (by exact @boundg23) (by decide) (by decide)

def g208p1 : Rule (edge g208) :=
  labelled_rule g208 g1 g209 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 12 (by exact @boundg1) (by exact @boundg209) (by decide) (by decide)

theorem boundg208 : Universal (edge g208) 14 :=
  by_window ([g208p2, g208p1] : List (Rule (edge g208))).get 14 0 6 (by decide) (by decide)

def g206p9 : Rule (edge g206) :=
  labelled_rule g206 g208 g196 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    14 3 (by exact @boundg208) (by exact @boundg196) (by decide) (by decide)

theorem boundg206 : Universal (edge g206) 21 :=
  by_window ([g206p2, g206p9] : List (Rule (edge g206))).get 21 8 3 (by decide) (by decide)

def g203p10 : Rule (edge g203) :=
  labelled_rule g203 g206 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inr ()), .inl 10, .inl 11, .inl 12]).get
    21 0 (by exact @boundg206) (by exact @boundg1) (by decide) (by decide)

def g203p9 : Rule (edge g203) :=
  labelled_rule g203 g208 g199 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    14 4 (by exact @boundg208) (by exact @boundg199) (by decide) (by decide)

theorem boundg203 : Universal (edge g203) 25 :=
  by_window ([g203p2, g203p10, g203p9] : List (Rule (edge g203))).get 25 10 0 (by decide) (by decide)

def g211 : Edges 13 := [(0,8), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (8,9), (8,10), (8,11), (8,12)]

theorem boundg211 : Universal (edge g211) 16 :=
  combine_pieces g211 g210 g201 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    12 9 (by exact @boundg210) (by exact @boundg201) (by decide) (by decide)

def g212 : Edges 16 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (10,11), (12,9), (13,9), (14,9), (15,9)]

def g213 : Edges 14 := [(0,11), (0,12), (0,13), (1,0), (1,2), (1,7), (2,3), (2,4), (2,5), (2,6), (7,8), (7,9), (7,10)]

noncomputable def middle12grade : Fin 14 → ℕ := ([0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g213) 25 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g213) middle12grade 25 11 14 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (7,1,true,0), (11,0,true,0), (12,0,true,0), (13,0,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g213) (edge g23) middle12grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g214 : Edges 13 := [(0,10), (0,11), (0,12), (1,2), (1,3), (1,4), (1,5), (6,7), (6,8), (6,9)]

def g215 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

def g216 : Edges 8 := [(0,5), (0,6), (0,7), (1,2), (1,3), (1,4)]

theorem boundg215 : Universal (edge g215) 8 :=
  LeafCertificates.relabel g215 PortBatch.g84 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg216 : Universal (edge g216) 10 :=
  LeafCertificates.relabel g216 PortBatch.g541 ([1, 5, 4, 6, 7, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg541) (by decide)

theorem boundg214 : Universal (edge g214) 15 :=
  combine_pieces g214 g215 g216 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    8 10 (by exact @boundg215) (by exact @boundg216) (by decide) (by decide)

def g213p1 : Rule (edge g213) :=
  labelled_rule g213 g1 g214 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg1) (by exact @boundg214) (by decide) (by decide)

def g217 : Edges 9 := [(0,6), (0,7), (0,8), (1,0), (1,2), (2,3), (2,4), (2,5)]

def g218 : Edges 5 := [(0,1), (1,2), (1,3), (1,4)]

theorem boundg218 : Universal (edge g218) 7 :=
  LeafCertificates.relabel g218 g180 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg180) (by decide)

def g217p0 : Rule (edge g217) :=
  labelled_rule g217 g218 g196 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    7 3 (by exact @boundg218) (by exact @boundg196) (by decide) (by decide)

def g219 : Edges 8 := [(0,5), (0,6), (0,7), (1,0), (1,2), (2,3), (2,4)]

theorem boundg219 : Universal (edge g219) 11 :=
  LeafCertificates.relabel g219 PortBatch.g775 ([1, 0, 5, 6, 7, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg775) (by decide)

def g217p3 : Rule (edge g217) :=
  labelled_rule g217 g219 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @boundg219) (by exact @boundg1) (by decide) (by decide)

theorem boundg217 : Universal (edge g217) 14 :=
  by_window ([g217p0, g217p3] : List (Rule (edge g217))).get 14 7 0 (by decide) (by decide)

def g213p2 : Rule (edge g213) :=
  labelled_rule g213 g217 g199 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @boundg217) (by exact @boundg199) (by decide) (by decide)

def g220 : Edges 13 := [(0,10), (0,11), (0,12), (1,0), (1,2), (1,7), (2,3), (2,4), (2,5), (2,6), (7,8), (7,9)]

def g220p2 : Rule (edge g220) :=
  labelled_rule g220 g219 g199 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg219) (by exact @boundg199) (by decide) (by decide)

def g221 : Edges 12 := [(0,9), (0,10), (0,11), (1,0), (1,2), (1,7), (2,3), (2,4), (2,5), (2,6), (7,8)]

def g222 : Edges 7 := [(0,4), (0,5), (0,6), (1,0), (1,2), (2,3)]

theorem boundg222 : Universal (edge g222) 9 :=
  LeafCertificates.relabel g222 PortBatch.g287 ([2, 1, 0, 6, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg287) (by decide)

def g221p2 : Rule (edge g221) :=
  labelled_rule g221 g222 g199 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 4 (by exact @boundg222) (by exact @boundg199) (by decide) (by decide)

def g223 : Edges 11 := [(0,9), (0,10), (1,0), (1,2), (1,7), (2,3), (2,4), (2,5), (2,6), (7,8)]

def g224 : Edges 6 := [(0,4), (0,5), (1,0), (1,2), (2,3)]

theorem boundg224 : Universal (edge g224) 7 :=
  LeafCertificates.relabel g224 PortBatch.g254 ([2, 1, 0, 5, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg254) (by decide)

def g223p2 : Rule (edge g223) :=
  labelled_rule g223 g224 g199 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 4 (by exact @boundg224) (by exact @boundg199) (by decide) (by decide)

def g225 : Edges 8 := [(0,1), (0,6), (1,2), (1,3), (1,4), (1,5), (6,7)]

def g226 : Edges 3 := [(0,1), (1,2)]

theorem boundg226 : Universal (edge g226) 3 :=
  LeafCertificates.relabel g226 g96 ([2, 1, 0]).get false (by decide) (by decide) (by exact @boundg96) (by decide)

def g225p1 : Rule (edge g225) :=
  labelled_rule g225 g226 g199 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2]).get
    3 4 (by exact @boundg226) (by exact @boundg199) (by decide) (by decide)

def g227 : Edges 7 := [(0,1), (0,2), (0,3), (0,4), (5,6)]

theorem boundg227 : Universal (edge g227) 8 :=
  LeafCertificates.relabel g227 PortBatch.g130 ([1, 2, 3, 4, 5, 6, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg130) (by decide)

def g225p0 : Rule (edge g225) :=
  labelled_rule g225 g1 g227 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg227) (by decide) (by decide)

theorem boundg225 : Universal (edge g225) 11 :=
  by_window ([g225p1, g225p0] : List (Rule (edge g225))).get 11 0 4 (by decide) (by decide)

def g223p0 : Rule (edge g223) :=
  labelled_rule g223 g225 g22 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1)]).get
    11 2 (by exact @boundg225) (by exact @boundg22) (by decide) (by decide)

def g228 : Edges 9 := [(0,7), (0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6)]

theorem boundg228 : Universal (edge g228) 13 :=
  LeafCertificates.relabel g228 PortBatch.g890 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg890) (by decide)

def g223p7 : Rule (edge g223) :=
  labelled_rule g223 g228 g23 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inl 7, .inl 8]).get
    13 1 (by exact @boundg228) (by exact @boundg23) (by decide) (by decide)

theorem boundg223 : Universal (edge g223) 15 :=
  by_window ([g223p2, g223p0, g223p7] : List (Rule (edge g223))).get 15 7 1 (by decide) (by decide)

def g221p9 : Rule (edge g221) :=
  labelled_rule g221 g223 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10]).get
    15 0 (by exact @boundg223) (by exact @boundg1) (by decide) (by decide)

def g221p0 : Rule (edge g221) :=
  labelled_rule g221 g225 g196 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    11 3 (by exact @boundg225) (by exact @boundg196) (by decide) (by decide)

theorem boundg221 : Universal (edge g221) 18 :=
  by_window ([g221p2, g221p9, g221p0] : List (Rule (edge g221))).get 18 9 0 (by decide) (by decide)

def g220p8 : Rule (edge g220) :=
  labelled_rule g220 g221 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg221) (by exact @boundg1) (by decide) (by decide)

theorem boundg220 : Universal (edge g220) 22 :=
  by_window ([g220p2, g220p8] : List (Rule (edge g220))).get 22 11 0 (by decide) (by decide)

def g213p8 : Rule (edge g213) :=
  labelled_rule g213 g220 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 0 (by exact @boundg220) (by exact @boundg1) (by decide) (by decide)

def g229 : Edges 10 := [(0,1), (0,6), (1,2), (1,3), (1,4), (1,5), (6,7), (6,8), (6,9)]

def g229p1 : Rule (edge g229) :=
  labelled_rule g229 g218 g199 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg218) (by exact @boundg199) (by decide) (by decide)

def g230 : Edges 9 := [(0,1), (0,6), (1,2), (1,3), (1,4), (1,5), (6,7), (6,8)]

theorem boundg230 : Universal (edge g230) 13 :=
  LeafCertificates.relabel g230 g228 ([1, 2, 3, 4, 5, 6, 0, 7, 8]).get false (by decide) (by decide) (by exact @boundg228) (by decide)

def g229p7 : Rule (edge g229) :=
  labelled_rule g229 g230 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8]).get
    13 0 (by exact @boundg230) (by exact @boundg1) (by decide) (by decide)

def g229p6 : Rule (edge g229) :=
  labelled_rule g229 g201 g196 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    9 3 (by exact @boundg201) (by exact @boundg196) (by decide) (by decide)

theorem boundg229 : Universal (edge g229) 16 :=
  by_window ([g229p1, g229p7, g229p6] : List (Rule (edge g229))).get 16 7 0 (by decide) (by decide)

def g213p0 : Rule (edge g213) :=
  labelled_rule g213 g229 g196 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    16 3 (by exact @boundg229) (by exact @boundg196) (by decide) (by decide)

theorem boundg213 : Universal (edge g213) 25 :=
  ScoreSeed.by_scores ([g213p1, g213p2, g213p8, g213p0] : List (Rule (edge g213))).get 25 11 14 (by decide) middle12

def g231 : Edges 16 := [(0,1), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,1), (8,7), (9,7), (10,7), (11,12), (13,0), (14,0), (15,0)]

def g232 : Edges 16 := [(0,1), (0,14), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (10,9), (11,9), (12,9), (13,9), (14,15)]

def g233 : Edges 14 := [(0,9), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,2), (9,10), (9,11), (9,12), (9,13)]

theorem boundg233 : Universal (edge g233) 25 :=
  LeafCertificates.relabel g233 g190 ([0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @boundg190) (by decide)

def g234 : Edges 13 := [(0,8), (1,2), (1,3), (1,4), (1,5), (1,6), (7,1), (8,9), (8,10), (8,11), (8,12)]

theorem boundg234 : Universal (edge g234) 16 :=
  LeafCertificates.relabel g234 g200 ([0, 1, 3, 4, 5, 6, 7, 2, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg200) (by decide)

def g235 : Edges 16 := [(0,9), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,2), (9,10), (9,11), (9,12), (9,13), (14,0), (15,14)]

def g236 : Edges 14 := [(0,9), (0,10), (0,11), (0,12), (0,13), (1,0), (1,2), (2,5), (2,6), (2,7), (2,8), (3,2), (4,2)]

def g237 : Edges 9 := [(0,4), (0,5), (0,6), (0,7), (0,8), (1,0)]

theorem boundg237 : Universal (edge g237) 11 :=
  combine_pieces g237 g198 g22 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 2 (by exact @boundg198) (by exact @boundg22) (by decide) (by decide)

def g236p2 : Rule (edge g236) :=
  labelled_rule g236 g237 g199 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 4 (by exact @boundg237) (by exact @boundg199) (by decide) (by decide)

def g238 : Edges 13 := [(0,8), (0,9), (0,10), (0,11), (0,12), (1,0), (1,2), (2,5), (2,6), (2,7), (3,2), (4,2)]

noncomputable def middle13grade : Fin 13 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g238) 21 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g238) middle13grade 21 10 14 {0}
    [(8,0,true,0), (9,0,true,0), (1,0,false,0), (2,1,true,0), (5,2,true,0), (6,2,true,0), (3,2,false,0), (4,2,false,0), (10,0,true,0), (11,0,true,0), (12,0,true,0), (7,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g238) (edge g23) middle13grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 14 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g238p2 : Rule (edge g238) :=
  labelled_rule g238 g237 g196 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 3 (by exact @boundg237) (by exact @boundg196) (by decide) (by decide)

def g239 : Edges 12 := [(0,7), (0,8), (0,9), (0,10), (0,11), (1,4), (1,5), (1,6), (2,1), (3,1)]

def g240 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (0,5)]

def g241 : Edges 6 := [(0,3), (0,4), (0,5), (1,0), (2,0)]

def g240p0 : Rule (edge g240) :=
  labelled_rule g240 g1 g192 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg192) (by decide) (by decide)

theorem boundg240 : Universal (edge g240) 10 :=
  by_window ([g240p0] : List (Rule (edge g240))).get 10 0 5 (by decide) (by decide)

theorem boundg241 : Universal (edge g241) 9 :=
  LeafCertificates.relabel g241 PortBatch.g379 ([1, 4, 5, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg239 : Universal (edge g239) 15 :=
  combine_pieces g239 g240 g241 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 9 (by exact @boundg240) (by exact @boundg241) (by decide) (by decide)

def g238p1 : Rule (edge g238) :=
  labelled_rule g238 g1 g239 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @boundg1) (by exact @boundg239) (by decide) (by decide)

def g242 : Edges 12 := [(0,7), (0,8), (0,9), (0,10), (0,11), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2)]

def g242p2 : Rule (edge g242) :=
  labelled_rule g242 g237 g22 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 2 (by exact @boundg237) (by exact @boundg22) (by decide) (by decide)

def g243 : Edges 6 := [(0,1), (1,4), (1,5), (2,1), (3,1)]

theorem boundg243 : Universal (edge g243) 9 :=
  LeafCertificates.relabel g243 g241 ([3, 0, 4, 5, 1, 2]).get true (by decide) (by decide) (by exact @boundg241) (by decide)

def g242p0 : Rule (edge g242) :=
  labelled_rule g242 g243 g192 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    9 5 (by exact @boundg243) (by exact @boundg192) (by decide) (by decide)

def g244 : Edges 11 := [(0,6), (0,7), (0,8), (0,9), (0,10), (1,0), (1,2), (2,5), (3,2), (4,2)]

def g245 : Edges 5 := [(0,1), (1,4), (2,1), (3,1)]

theorem boundg245 : Universal (edge g245) 7 :=
  LeafCertificates.relabel g245 g218 ([2, 1, 3, 4, 0]).get true (by decide) (by decide) (by exact @boundg218) (by decide)

def g244p0 : Rule (edge g244) :=
  labelled_rule g244 g245 g192 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    7 5 (by exact @boundg245) (by exact @boundg192) (by decide) (by decide)

def g244p2 : Rule (edge g244) :=
  labelled_rule g244 g237 g23 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 1 (by exact @boundg237) (by exact @boundg23) (by decide) (by decide)

theorem boundg244 : Universal (edge g244) 16 :=
  by_window ([g244p0, g244p2] : List (Rule (edge g244))).get 16 7 1 (by decide) (by decide)

def g242p5 : Rule (edge g242) :=
  labelled_rule g242 g244 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg244) (by exact @boundg1) (by decide) (by decide)

theorem boundg242 : Universal (edge g242) 18 :=
  by_window ([g242p2, g242p0, g242p5] : List (Rule (edge g242))).get 18 9 0 (by decide) (by decide)

def g238p5 : Rule (edge g238) :=
  labelled_rule g238 g242 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg242) (by exact @boundg1) (by decide) (by decide)

theorem boundg238 : Universal (edge g238) 21 :=
  ScoreSeed.by_scores ([g238p2, g238p1, g238p5] : List (Rule (edge g238))).get 21 10 14 (by decide) middle13

def g236p5 : Rule (edge g236) :=
  labelled_rule g236 g238 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 0 (by exact @boundg238) (by exact @boundg1) (by decide) (by decide)

theorem boundg236 : Universal (edge g236) 25 :=
  by_window ([g236p2, g236p5] : List (Rule (edge g236))).get 25 11 0 (by decide) (by decide)

def g246 : Edges 13 := [(0,8), (0,9), (0,10), (0,11), (0,12), (1,4), (1,5), (1,6), (1,7), (2,1), (3,1)]

def g247 : Edges 7 := [(0,3), (0,4), (0,5), (0,6), (1,0), (2,0)]

def g247p0 : Rule (edge g247) :=
  labelled_rule g247 g22 g199 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    2 4 (by exact @boundg22) (by exact @boundg199) (by decide) (by decide)

theorem boundg247 : Universal (edge g247) 11 :=
  by_window ([g247p0] : List (Rule (edge g247))).get 11 2 4 (by decide) (by decide)

theorem boundg246 : Universal (edge g246) 17 :=
  combine_pieces g246 g240 g247 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 11 (by exact @boundg240) (by exact @boundg247) (by decide) (by decide)

def g248 : Edges 16 := [(0,1), (0,9), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2), (9,10), (11,0), (12,0), (13,0), (14,0), (15,0)]

def g249 : Edges 14 := [(0,9), (0,10), (0,11), (0,12), (0,13), (1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (2,8), (3,2)]

def rootpathsg249 : Rooting (edge g249) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0]).get,([1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

theorem pathsg249 : Universal (edge g249) 26 := by
  intro V _ R ht size
  exact rootpathsg249.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

def g250 : Edges 13 := [(0,8), (0,9), (0,10), (0,11), (0,12), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]

theorem boundg250 : Universal (edge g250) 17 :=
  combine_pieces g250 g240 g198 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 11 (by exact @boundg240) (by exact @boundg198) (by decide) (by decide)

def g251 : Edges 16 := [(0,1), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,10), (11,0), (12,0), (13,0), (14,0), (15,0)]

def g252 : Edges 14 := [(0,9), (0,10), (0,11), (0,12), (0,13), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8)]

def rootpathsg252 : Rooting (edge g252) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0]).get,([1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

theorem pathsg252 : Universal (edge g252) 26 := by
  intro V _ R ht size
  exact rootpathsg252.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

def g253 : Edges 13 := [(0,8), (0,9), (0,10), (0,11), (0,12), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]

theorem boundg253 : Universal (edge g253) 17 :=
  combine_pieces g253 g210 g240 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    12 10 (by exact @boundg210) (by exact @boundg240) (by decide) (by decide)

def g254 : Edges 16 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,10), (11,0), (12,0), (13,0), (14,0), (15,0)]

def g255 : Edges 14 := [(0,1), (0,9), (0,10), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (11,0), (12,0), (13,0)]

def g256 : Edges 10 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g257 : Edges 8 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g257p1 : Rule (edge g257) :=
  labelled_rule g257 g192 g22 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg192) (by exact @boundg22) (by decide) (by decide)

theorem boundg257 : Universal (edge g257) 13 :=
  by_window ([g257p1] : List (Rule (edge g257))).get 13 5 2 (by decide) (by decide)

theorem boundg256 : Universal (edge g256) 13 :=
  combine_pieces g256 g257 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    13 2 (by exact @boundg257) (by exact @boundg22) (by decide) (by decide)

def g255p0 : Rule (edge g255) :=
  labelled_rule g255 g196 g256 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    3 13 (by exact @boundg196) (by exact @boundg256) (by decide) (by decide)

def g258 : Edges 13 := [(0,1), (0,9), (0,10), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (11,0), (12,0)]

def g259 : Edges 7 := [(0,1), (0,3), (0,4), (5,0), (6,0)]

theorem boundg259 : Universal (edge g259) 9 :=
  LeafCertificates.relabel g259 PortBatch.g425 ([2, 1, 0, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg425) (by decide)

def g258p2 : Rule (edge g258) :=
  labelled_rule g258 g192 g259 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 9 (by exact @boundg192) (by exact @boundg259) (by decide) (by decide)

def g258p0 : Rule (edge g258) :=
  labelled_rule g258 g22 g256 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 13 (by exact @boundg22) (by exact @boundg256) (by decide) (by decide)

def g260 : Edges 12 := [(0,1), (0,8), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (10,0), (11,0)]

noncomputable def middle14grade : Fin 12 → ℕ := ([0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g260) 17 4 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g260) middle14grade 17 4 8 {2}
    [(1,2,true,0), (0,1,false,0), (8,0,true,0), (9,0,true,0), (3,2,true,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (7,2,false,0), (10,0,false,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g260) (edge g23) middle14grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g261 : Edges 9 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1)]

def g262 : Edges 7 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1)]

theorem boundg262 : Universal (edge g262) 11 :=
  LeafCertificates.relabel g262 g247 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg247) (by decide)

theorem boundg261 : Universal (edge g261) 11 :=
  combine_pieces g261 g262 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @boundg262) (by exact @boundg22) (by decide) (by decide)

def g260p0 : Rule (edge g260) :=
  labelled_rule g260 g22 g261 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 11 (by exact @boundg22) (by exact @boundg261) (by decide) (by decide)

def g263 : Edges 11 := [(0,7), (0,8), (1,2), (3,1), (4,1), (5,1), (6,1), (9,0), (10,0)]

def g264 : Edges 6 := [(0,1), (2,0), (3,0), (4,0), (5,0)]

def g265 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

theorem boundg264 : Universal (edge g264) 9 :=
  LeafCertificates.relabel g264 g201 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg201) (by decide)

theorem boundg265 : Universal (edge g265) 7 :=
  LeafCertificates.relabel g265 PortBatch.g90 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem boundg263 : Universal (edge g263) 13 :=
  combine_pieces g263 g264 g265 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 7 (by exact @boundg264) (by exact @boundg265) (by decide) (by decide)

def g260p1 : Rule (edge g260) :=
  labelled_rule g260 g263 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg263) (by exact @boundg1) (by decide) (by decide)

def g260p2 : Rule (edge g260) :=
  labelled_rule g260 g199 g259 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 9 (by exact @boundg199) (by exact @boundg259) (by decide) (by decide)

def g266 : Edges 11 := [(0,1), (0,8), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (10,0)]

def g267 : Edges 6 := [(0,1), (0,3), (0,4), (5,0)]

theorem boundg267 : Universal (edge g267) 7 :=
  LeafCertificates.relabel g267 PortBatch.g373 ([1, 2, 5, 3, 4, 0]).get true (by decide) (by decide) (by exact @PortBatch.boundg373) (by decide)

def g266p2 : Rule (edge g266) :=
  labelled_rule g266 g199 g267 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg199) (by exact @boundg267) (by decide) (by decide)

def g266p0 : Rule (edge g266) :=
  labelled_rule g266 g23 g261 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 11 (by exact @boundg23) (by exact @boundg261) (by decide) (by decide)

theorem boundg266 : Universal (edge g266) 15 :=
  by_window ([g266p2, g266p0] : List (Rule (edge g266))).get 15 1 7 (by decide) (by decide)

def g260p10 : Rule (edge g260) :=
  labelled_rule g260 g1 g266 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10)]).get
    0 15 (by exact @boundg1) (by exact @boundg266) (by decide) (by decide)

theorem boundg260 : Universal (edge g260) 17 :=
  ScoreSeed.by_scores ([g260p0, g260p1, g260p2, g260p10] : List (Rule (edge g260))).get 17 4 8 (by decide) middle14

def g258p4 : Rule (edge g258) :=
  labelled_rule g258 g1 g260 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg1) (by exact @boundg260) (by decide) (by decide)

theorem boundg258 : Universal (edge g258) 19 :=
  by_window ([g258p2, g258p0, g258p4] : List (Rule (edge g258))).get 19 0 9 (by decide) (by decide)

def g255p11 : Rule (edge g255) :=
  labelled_rule g255 g1 g258 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg1) (by exact @boundg258) (by decide) (by decide)

def g268 : Edges 8 := [(0,1), (0,3), (0,4), (5,0), (6,0), (7,0)]

def g269 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,0), (6,0)]

def g269p0 : Rule (edge g269) :=
  labelled_rule g269 g196 g196 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    3 3 (by exact @boundg196) (by exact @boundg196) (by decide) (by decide)

theorem boundg269 : Universal (edge g269) 11 :=
  by_window ([g269p0] : List (Rule (edge g269))).get 11 3 3 (by decide) (by decide)

theorem boundg268 : Universal (edge g268) 11 :=
  combine_pieces g268 g269 g23 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 1 (by exact @boundg269) (by exact @boundg23) (by decide) (by decide)

def g255p2 : Rule (edge g255) :=
  labelled_rule g255 g192 g268 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 11 (by exact @boundg192) (by exact @boundg268) (by decide) (by decide)

theorem boundg255 : Universal (edge g255) 22 :=
  by_window ([g255p0, g255p11, g255p2] : List (Rule (edge g255))).get 22 0 11 (by decide) (by decide)

def g270 : Edges 16 := [(0,1), (0,11), (0,12), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (10,9), (13,0), (14,0), (15,0)]

def g271 : Edges 14 := [(0,1), (0,9), (0,10), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (11,0), (12,0), (13,0)]

def g272 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g273 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g273p1 : Rule (edge g273) :=
  labelled_rule g273 g205 g23 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg205) (by exact @boundg23) (by decide) (by decide)

theorem boundg273 : Universal (edge g273) 13 :=
  by_window ([g273p1] : List (Rule (edge g273))).get 13 6 1 (by decide) (by decide)

theorem boundg272 : Universal (edge g272) 13 :=
  combine_pieces g272 g273 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    13 2 (by exact @boundg273) (by exact @boundg22) (by decide) (by decide)

def g271p0 : Rule (edge g271) :=
  labelled_rule g271 g196 g272 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    3 13 (by exact @boundg196) (by exact @boundg272) (by decide) (by decide)

def g274 : Edges 13 := [(0,1), (0,9), (0,10), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (11,0), (12,0)]

def g274p0 : Rule (edge g274) :=
  labelled_rule g274 g22 g272 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 13 (by exact @boundg22) (by exact @boundg272) (by decide) (by decide)

def g275 : Edges 6 := [(0,1), (0,2), (0,3), (4,0), (5,0)]

theorem boundg275 : Universal (edge g275) 9 :=
  LeafCertificates.relabel g275 g243 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg243) (by decide)

def g274p2 : Rule (edge g274) :=
  labelled_rule g274 g205 g275 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 9 (by exact @boundg205) (by exact @boundg275) (by decide) (by decide)

def g276 : Edges 12 := [(0,1), (0,8), (0,9), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (10,0), (11,0)]

theorem boundg276 : Universal (edge g276) 18 :=
  LeafCertificates.relabel g276 g242 ([2, 1, 0, 7, 8, 9, 10, 11, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg242) (by decide)

def g274p3 : Rule (edge g274) :=
  labelled_rule g274 g1 g276 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg1) (by exact @boundg276) (by decide) (by decide)

theorem boundg274 : Universal (edge g274) 20 :=
  by_window ([g274p0, g274p2, g274p3] : List (Rule (edge g274))).get 20 0 9 (by decide) (by decide)

def g271p11 : Rule (edge g271) :=
  labelled_rule g271 g1 g274 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg1) (by exact @boundg274) (by decide) (by decide)

def g271p2 : Rule (edge g271) :=
  labelled_rule g271 g205 g269 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 11 (by exact @boundg205) (by exact @boundg269) (by decide) (by decide)

theorem boundg271 : Universal (edge g271) 23 :=
  by_window ([g271p0, g271p11, g271p2] : List (Rule (edge g271))).get 23 0 11 (by decide) (by decide)

def g277 : Edges 16 := [(0,1), (0,11), (0,12), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (10,9), (13,0), (14,0), (15,0)]

def g278 : Edges 14 := [(0,1), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (10,0), (11,0), (12,0), (13,0)]

def g279 : Edges 8 := [(0,1), (0,3), (4,0), (5,0), (6,0), (7,0)]

def g280 : Edges 7 := [(0,1), (0,2), (3,0), (4,0), (5,0), (6,0)]

theorem boundg280 : Universal (edge g280) 11 :=
  LeafCertificates.relabel g280 g262 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg262) (by decide)

theorem boundg279 : Universal (edge g279) 11 :=
  combine_pieces g279 g280 g23 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 1 (by exact @boundg280) (by exact @boundg23) (by decide) (by decide)

def g278p2 : Rule (edge g278) :=
  labelled_rule g278 g192 g279 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 11 (by exact @boundg192) (by exact @boundg279) (by decide) (by decide)

def g281 : Edges 13 := [(0,1), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (10,0), (11,0), (12,0)]

def g282 : Edges 7 := [(0,1), (0,3), (4,0), (5,0), (6,0)]

theorem boundg282 : Universal (edge g282) 9 :=
  LeafCertificates.relabel g282 g259 ([0, 5, 2, 6, 1, 3, 4]).get true (by decide) (by decide) (by exact @boundg259) (by decide)

def g281p2 : Rule (edge g281) :=
  labelled_rule g281 g192 g282 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 9 (by exact @boundg192) (by exact @boundg282) (by decide) (by decide)

def g283 : Edges 12 := [(0,1), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (10,0), (11,0)]

def g284 : Edges 6 := [(0,1), (0,3), (4,0), (5,0)]

theorem boundg284 : Universal (edge g284) 7 :=
  combine_pieces g284 g265 g23 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4]).get
    7 1 (by exact @boundg265) (by exact @boundg23) (by decide) (by decide)

def g283p2 : Rule (edge g283) :=
  labelled_rule g283 g192 g284 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 7 (by exact @boundg192) (by exact @boundg284) (by decide) (by decide)

def g285 : Edges 9 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1)]

theorem boundg285 : Universal (edge g285) 13 :=
  combine_pieces g285 g257 g23 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    13 1 (by exact @boundg257) (by exact @boundg23) (by decide) (by decide)

def g283p0 : Rule (edge g283) :=
  labelled_rule g283 g22 g285 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 13 (by exact @boundg22) (by exact @boundg285) (by decide) (by decide)

theorem boundg283 : Universal (edge g283) 18 :=
  by_window ([g283p2, g283p0] : List (Rule (edge g283))).get 18 2 7 (by decide) (by decide)

def g281p10 : Rule (edge g281) :=
  labelled_rule g281 g1 g283 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg1) (by exact @boundg283) (by decide) (by decide)

def g281p0 : Rule (edge g281) :=
  labelled_rule g281 g196 g285 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    3 13 (by exact @boundg196) (by exact @boundg285) (by decide) (by decide)

theorem boundg281 : Universal (edge g281) 21 :=
  by_window ([g281p2, g281p10, g281p0] : List (Rule (edge g281))).get 21 0 9 (by decide) (by decide)

def g278p10 : Rule (edge g278) :=
  labelled_rule g278 g1 g281 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 21 (by exact @boundg1) (by exact @boundg281) (by decide) (by decide)

def g278p0 : Rule (edge g278) :=
  labelled_rule g278 g199 g285 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 13 (by exact @boundg199) (by exact @boundg285) (by decide) (by decide)

theorem boundg278 : Universal (edge g278) 25 :=
  by_window ([g278p2, g278p10, g278p0] : List (Rule (edge g278))).get 25 0 11 (by decide) (by decide)

def g286 : Edges 16 := [(0,1), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (10,9), (12,0), (13,0), (14,0), (15,0)]

def g287 : Edges 14 := [(0,13), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,8)]

def g288 : Edges 14 := [(0,1), (0,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,7), (8,9), (8,10), (8,11), (8,12), (13,0)]

noncomputable def middle15grade : Fin 14 → ℕ := ([0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g288) 25 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g288) middle15grade 25 9 13 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (12,8,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (13,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g288) (edge g23) middle15grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g289 : Edges 13 := [(0,12), (1,0), (6,0), (6,7), (8,7), (9,7), (10,7), (11,7)]

def g290 : Edges 9 := [(0,8), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (7,3)]

theorem boundg290 : Universal (edge g290) 14 :=
  LeafCertificates.relabel g290 PortBatch.g532 ([0, 8, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg532) (by decide)

theorem boundg289 : Universal (edge g289) 14 :=
  combine_pieces g289 g290 g199 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @boundg290) (by exact @boundg199) (by decide) (by decide)

def g287p2 : Rule (edge g287) :=
  labelled_rule g287 g289 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg289) (by exact @boundg1) (by decide) (by decide)

def g291 : Edges 13 := [(0,12), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7), (8,7), (9,7), (10,7), (11,7)]

def g292 : Edges 8 := [(0,7), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2)]

def g293 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

noncomputable def middle16grade : Fin 8 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle16 : PortOrder.Middle (edge g292) 13 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g292) middle16grade 13 6 7 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (0,1,true,0), (7,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g292) (edge g23) middle16grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 7 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g294 : Edges 7 := [(0,6), (1,0)]

theorem boundg294 : Universal (edge g294) 7 :=
  LeafCertificates.relabel g294 PortBatch.g904 ([0, 6, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg904) (by decide)

def g292p2 : Rule (edge g292) :=
  labelled_rule g292 g294 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg294) (by exact @boundg1) (by decide) (by decide)

def g295 : Edges 7 := [(0,6), (2,1), (3,1), (4,1), (5,1)]

theorem boundg295 : Universal (edge g295) 8 :=
  LeafCertificates.relabel g295 g227 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg227) (by decide)

def g292p1 : Rule (edge g292) :=
  labelled_rule g292 g1 g295 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg295) (by decide) (by decide)

theorem boundg292 : Universal (edge g292) 13 :=
  ScoreSeed.by_scores ([g292p2, g292p1] : List (Rule (edge g292))).get 13 6 7 (by decide) middle16

theorem boundg293 : Universal (edge g293) 8 :=
  LeafCertificates.relabel g293 g215 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg215) (by decide)

theorem boundg291 : Universal (edge g291) 16 :=
  combine_pieces g291 g292 g293 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @boundg292) (by exact @boundg293) (by decide) (by decide)

def g287p1 : Rule (edge g287) :=
  labelled_rule g287 g1 g291 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg1) (by exact @boundg291) (by decide) (by decide)

theorem boundg287 : Universal (edge g287) 25 :=
  ScoreSeed.by_scores ([g287p2, g287p1] : List (Rule (edge g287))).get 25 11 15 (by decide) (PortOrder.turn_middle (D:=edge g287) (E:=edge g288) (by decide) middle15 (by decide))

def g296 : Edges 16 := [(0,1), (0,7), (0,13), (2,1), (2,3), (2,4), (2,5), (2,6), (8,7), (8,9), (8,10), (8,11), (8,12), (13,14), (15,0)]

def g297 : Edges 14 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,0), (8,7), (8,9), (10,7), (11,7), (12,7), (13,7)]

def g298 : Edges 9 := [(2,0), (3,2), (3,4), (5,2), (6,2), (7,2), (8,2)]

def g299 : Edges 8 := [(1,0), (2,1), (2,3), (4,1), (5,1), (6,1), (7,1)]

def g300 : Edges 6 := [(0,1)]

theorem boundg300 : Universal (edge g300) 6 :=
  LeafCertificates.relabel g300 PortBatch.g508 ([5, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg508) (by decide)

def g299p1 : Rule (edge g299) :=
  labelled_rule g299 g300 g23 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg300) (by exact @boundg23) (by decide) (by decide)

def g301 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1)]

theorem boundg301 : Universal (edge g301) 11 :=
  LeafCertificates.relabel g301 g198 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg198) (by decide)

def g299p3 : Rule (edge g299) :=
  labelled_rule g299 g301 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 0 (by exact @boundg301) (by exact @boundg1) (by decide) (by decide)

theorem boundg299 : Universal (edge g299) 12 :=
  by_window ([g299p1, g299p3] : List (Rule (edge g299))).get 12 6 0 (by decide) (by decide)

theorem boundg298 : Universal (edge g298) 12 :=
  combine_pieces g298 g299 g23 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 1 (by exact @boundg299) (by exact @boundg23) (by decide) (by decide)

def g297p1 : Rule (edge g297) :=
  labelled_rule g297 g199 g298 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 12 (by exact @boundg199) (by exact @boundg298) (by decide) (by decide)

def g302 : Edges 13 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,0), (7,6), (7,8), (9,6), (10,6), (11,6), (12,6)]

def g302p1 : Rule (edge g302) :=
  labelled_rule g302 g196 g298 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @boundg196) (by exact @boundg298) (by decide) (by decide)

def g303 : Edges 6 := [(1,0), (1,2), (3,1), (4,1), (5,1)]

theorem boundg303 : Universal (edge g303) 9 :=
  LeafCertificates.relabel g303 g275 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg275) (by decide)

def g302p6 : Rule (edge g302) :=
  labelled_rule g302 g300 g303 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 9 (by exact @boundg300) (by exact @boundg303) (by decide) (by decide)

def g304 : Edges 12 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,0), (8,6), (9,6), (10,6), (11,6)]

def g305 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,0), (7,6), (8,6), (9,6), (10,6)]

noncomputable def middle17grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle17 : PortOrder.Middle (edge g305) 17 5 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g305) middle17grade 17 5 8 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,false,0), (4,1,false,0), (6,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (10,6,false,0), (5,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g305) (edge g23) middle17grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg23) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g306 : Edges 10 := [(0,1), (2,0), (3,0), (4,0), (6,5), (7,5), (8,5), (9,5)]

def g307 : Edges 5 := [(0,1), (2,0), (3,0), (4,0)]

theorem boundg307 : Universal (edge g307) 7 :=
  LeafCertificates.relabel g307 g245 ([1, 4, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg245) (by decide)

theorem boundg306 : Universal (edge g306) 12 :=
  combine_pieces g306 g293 g307 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @boundg293) (by exact @boundg307) (by decide) (by decide)

def g305p0 : Rule (edge g305) :=
  labelled_rule g305 g306 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg306) (by exact @boundg1) (by decide) (by decide)

def g308 : Edges 7 := [(2,0), (3,2), (4,2), (5,2), (6,2)]

theorem boundg308 : Universal (edge g308) 9 :=
  LeafCertificates.relabel g308 PortBatch.g504 ([2, 6, 1, 0, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg504) (by decide)

def g305p1 : Rule (edge g305) :=
  labelled_rule g305 g196 g308 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 9 (by exact @boundg196) (by exact @boundg308) (by decide) (by decide)

def g309 : Edges 10 := [(1,0), (1,2), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g309p1 : Rule (edge g309) :=
  labelled_rule g309 g22 g308 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 9 (by exact @boundg22) (by exact @boundg308) (by decide) (by decide)

def g310 : Edges 5 := [(1,0), (1,2), (3,1), (4,1)]

theorem boundg310 : Universal (edge g310) 7 :=
  LeafCertificates.relabel g310 g265 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg265) (by decide)

def g309p5 : Rule (edge g309) :=
  labelled_rule g309 g199 g310 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 7 (by exact @boundg199) (by exact @boundg310) (by decide) (by decide)

def g311 : Edges 9 := [(1,0), (1,2), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5)]

theorem boundg311 : Universal (edge g311) 12 :=
  LeafCertificates.relabel g311 PortBatch.g371 ([1, 0, 6, 7, 8, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg371) (by decide)

def g309p6 : Rule (edge g309) :=
  labelled_rule g309 g1 g311 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg1) (by exact @boundg311) (by decide) (by decide)

theorem boundg309 : Universal (edge g309) 14 :=
  by_window ([g309p1, g309p5, g309p6] : List (Rule (edge g309))).get 14 0 7 (by decide) (by decide)

def g305p3 : Rule (edge g305) :=
  labelled_rule g305 g1 g309 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg1) (by exact @boundg309) (by decide) (by decide)

theorem boundg305 : Universal (edge g305) 17 :=
  ScoreSeed.by_scores ([g305p0, g305p1, g305p3] : List (Rule (edge g305))).get 17 5 8 (by decide) middle17

theorem boundg304 : Universal (edge g304) 17 :=
  combine_pieces g304 g305 g23 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 1 (by exact @boundg305) (by exact @boundg23) (by decide) (by decide)

def g302p7 : Rule (edge g302) :=
  labelled_rule g302 g1 g304 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg1) (by exact @boundg304) (by decide) (by decide)

theorem boundg302 : Universal (edge g302) 20 :=
  by_window ([g302p1, g302p6, g302p7] : List (Rule (edge g302))).get 20 0 9 (by decide) (by decide)

def g297p3 : Rule (edge g297) :=
  labelled_rule g297 g1 g302 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg1) (by exact @boundg302) (by decide) (by decide)

theorem boundg297 : Universal (edge g297) 24 :=
  by_window ([g297p1, g297p3] : List (Rule (edge g297))).get 24 0 12 (by decide) (by decide)

def g312 : Edges 16 := [(1,0), (1,4), (2,1), (3,2), (5,1), (6,1), (7,1), (8,1), (9,0), (10,9), (10,11), (12,9), (13,9), (14,9), (15,9)]

end SumnerLocal.ThreeArmBounds.Pivot.RootSlackBounds
