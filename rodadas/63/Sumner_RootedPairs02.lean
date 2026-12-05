import Sumner_EqualScore

namespace SumnerLocal.ThreeArmBounds.Pivot.RootedPairs02
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (13,12), (14,12), (15,12)]

def g1 : Edges 15 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (10,9), (12,11), (13,11), (14,11)]

def g2 : Edges 0 := []

def g3 : Edges 4 := [(0,1), (2,1), (3,1)]

def g4 : Edges 11 := [(0,1), (2,1), (3,1), (4,5), (6,5), (8,7), (9,7), (10,7)]

theorem boundg3 : Universal (edge g3) 6 :=
  LeafCertificates.relabel g3 PortPilot.g40 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g5 : Edges 7 := [(0,1), (2,1), (4,3), (5,3), (6,3)]

theorem boundg5 : Universal (edge g5) 8 :=
  LeafCertificates.relabel g5 PortBatch.g655 ([5, 4, 6, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg4 : Universal (edge g4) 12 :=
  combine_pieces g4 g3 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg3) (by exact @boundg5) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 16 :=
  combine_pieces g1 g3 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 0 :=
  LeafCertificates.relabel g2 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g6 : Edges 3 := []

def g7 : Edges 11 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (10,9)]

theorem boundg6 : Universal (edge g6) 3 :=
  LeafCertificates.relabel g6 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg7 : Universal (edge g7) 12 :=
  LeafCertificates.relabel g7 g4 ([0, 1, 2, 3, 8, 7, 9, 10, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg4) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g7 g2) (PortOrder.four_bounds g6 g2 g7 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg7) (by exact @boundg2))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g7 g2) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case32 : Universal (edge g0) 30 :=
  SingleCatalog.equal_score ([g0p0] : List (Rule (edge g0))).get a0 15 true (by decide) (by decide) (by decide)

def g8 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (13,12), (14,12), (15,12)]

def g9 : Edges 15 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (9,8), (9,10), (12,11), (13,11), (14,11)]

def g10 : Edges 11 := [(0,1), (2,1), (3,1), (5,4), (5,6), (8,7), (9,7), (10,7)]

def g11 : Edges 7 := [(1,0), (1,2), (4,3), (5,3), (6,3)]

theorem boundg11 : Universal (edge g11) 8 :=
  LeafCertificates.relabel g11 PortBatch.g652 ([5, 4, 6, 1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem boundg10 : Universal (edge g10) 12 :=
  combine_pieces g10 g3 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg3) (by exact @boundg11) (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 16 :=
  combine_pieces g9 g3 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg3) (by exact @boundg10) (by decide) (by decide)

def g8p0 : Rule (edge g8) :=
  labelled_rule g8 g9 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

def g12 : Edges 11 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (9,8), (9,10)]

theorem boundg12 : Universal (edge g12) 12 :=
  LeafCertificates.relabel g12 g10 ([0, 1, 2, 3, 8, 7, 9, 10, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg10) (by decide)

noncomputable def a1roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g8) :=
  PortOrder.labelled g8 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g12 g2) (PortOrder.four_bounds g6 g2 g12 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg12) (by exact @boundg2))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g12 g2) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case33 : Universal (edge g8) 30 :=
  SingleCatalog.equal_score ([g8p0] : List (Rule (edge g8))).get a1 15 true (by decide) (by decide) (by decide)

def g13 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (13,12), (14,12), (15,12)]

def g14 : Edges 15 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (10,9), (12,11), (13,11), (14,11)]

def g15 : Edges 11 := [(1,0), (1,2), (1,3), (4,5), (6,5), (8,7), (9,7), (10,7)]

def g16 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg16 : Universal (edge g16) 6 :=
  LeafCertificates.relabel g16 g3 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg3) (by decide)

theorem boundg15 : Universal (edge g15) 12 :=
  combine_pieces g15 g16 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg16) (by exact @boundg5) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 16 :=
  combine_pieces g14 g3 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg3) (by exact @boundg15) (by decide) (by decide)

def g13p0 : Rule (edge g13) :=
  labelled_rule g13 g14 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg14) (by exact @boundg2) (by decide) (by decide)

def g17 : Edges 11 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (10,9)]

theorem boundg17 : Universal (edge g17) 12 :=
  LeafCertificates.relabel g17 g15 ([8, 7, 9, 10, 0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg15) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g13) :=
  PortOrder.labelled g13 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g17 g2) (PortOrder.four_bounds g6 g2 g17 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg17) (by exact @boundg2))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g17 g2) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case34 : Universal (edge g13) 30 :=
  SingleCatalog.equal_score ([g13p0] : List (Rule (edge g13))).get a2 15 true (by decide) (by decide) (by decide)

def g18 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (13,12), (14,12), (15,12)]

def g19 : Edges 15 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (9,10), (12,11), (13,11), (14,11)]

def g20 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (5,6), (8,7), (9,7), (10,7)]

theorem boundg20 : Universal (edge g20) 12 :=
  LeafCertificates.relabel g20 g17 ([0, 1, 2, 3, 8, 9, 10, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @boundg17) (by decide)

theorem boundg19 : Universal (edge g19) 16 :=
  combine_pieces g19 g3 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg3) (by exact @boundg20) (by decide) (by decide)

def g18p0 : Rule (edge g18) :=
  labelled_rule g18 g19 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg19) (by exact @boundg2) (by decide) (by decide)

def g21 : Edges 11 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (9,10)]

theorem boundg21 : Universal (edge g21) 12 :=
  LeafCertificates.relabel g21 g20 ([8, 7, 9, 10, 0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg20) (by decide)

noncomputable def a3roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g18) :=
  PortOrder.labelled g18 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g21 g2) (PortOrder.four_bounds g6 g2 g21 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg21) (by exact @boundg2))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g18.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g21 g2) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case35 : Universal (edge g18) 30 :=
  SingleCatalog.equal_score ([g18p0] : List (Rule (edge g18))).get a3 15 true (by decide) (by decide) (by decide)

def g22 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (13,12), (14,12), (15,12)]

def g23 : Edges 15 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (10,9), (12,11), (13,11), (14,11)]

theorem boundg23 : Universal (edge g23) 16 :=
  LeafCertificates.relabel g23 g19 ([0, 1, 2, 3, 12, 11, 13, 14, 8, 9, 10, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @boundg19) (by decide)

def g22p0 : Rule (edge g22) :=
  labelled_rule g22 g23 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg23) (by exact @boundg2) (by decide) (by decide)

def g24 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (10,9)]

theorem boundg24 : Universal (edge g24) 12 :=
  LeafCertificates.relabel g24 g12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg12) (by decide)

noncomputable def a4roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g22) :=
  PortOrder.labelled g22 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g24 g2) (PortOrder.four_bounds g6 g2 g24 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg24) (by exact @boundg2))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g22.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g24 g2) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case36 : Universal (edge g22) 30 :=
  SingleCatalog.equal_score ([g22p0] : List (Rule (edge g22))).get a4 15 true (by decide) (by decide) (by decide)

def g25 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (13,12), (14,12), (15,12)]

def g26 : Edges 15 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (9,10), (12,11), (13,11), (14,11)]

theorem boundg26 : Universal (edge g26) 16 :=
  LeafCertificates.relabel g26 g14 ([0, 1, 2, 3, 12, 11, 13, 14, 8, 9, 10, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @boundg14) (by decide)

def g25p0 : Rule (edge g25) :=
  labelled_rule g25 g26 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg26) (by exact @boundg2) (by decide) (by decide)

def g27 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (9,10)]

theorem boundg27 : Universal (edge g27) 12 :=
  LeafCertificates.relabel g27 g7 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg7) (by decide)

noncomputable def a5roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g25) :=
  PortOrder.labelled g25 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g27 g2) (PortOrder.four_bounds g6 g2 g27 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg27) (by exact @boundg2))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g25.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g27 g2) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case37 : Universal (edge g25) 30 :=
  SingleCatalog.equal_score ([g25p0] : List (Rule (edge g25))).get a5 15 true (by decide) (by decide) (by decide)

def g28 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (9,11), (9,12), (13,0), (14,13), (15,13)]

def g29 : Edges 15 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (8,10), (8,11), (13,12), (14,12)]

theorem boundg29 : Universal (edge g29) 16 :=
  LeafCertificates.relabel g29 g26 ([0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 9, 8, 10]).get true (by decide) (by decide) (by exact @boundg26) (by decide)

def g28p0 : Rule (edge g28) :=
  labelled_rule g28 g29 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg29) (by exact @boundg2) (by decide) (by decide)

def g30 : Edges 2 := []

def g31 : Edges 12 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (8,10), (8,11)]

theorem boundg30 : Universal (edge g30) 2 :=
  LeafCertificates.relabel g30 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

def g32 : Edges 8 := [(0,1), (2,1), (3,1), (4,5), (4,6), (4,7)]

theorem boundg32 : Universal (edge g32) 10 :=
  LeafCertificates.relabel g32 PendantCorners06.g116 ([5, 0, 6, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg116) (by decide)

theorem boundg31 : Universal (edge g31) 14 :=
  combine_pieces g31 g3 g32 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 10 (by exact @boundg3) (by exact @boundg32) (by decide) (by decide)

noncomputable def a6roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g28) :=
  PortOrder.labelled g28 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g30 g2 g31 g2) (PortOrder.four_bounds g30 g2 g31 g2 (by exact @boundg30) (by exact @boundg2) (by exact @boundg31) (by exact @boundg2))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g28.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g30 g2 g31 g2) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case38 : Universal (edge g28) 30 :=
  SingleCatalog.equal_score ([g28p0] : List (Rule (edge g28))).get a6 15 true (by decide) (by decide) (by decide)

def g33 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (11,9), (12,9), (13,0), (13,14), (13,15)]

def g34 : Edges 15 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (9,8), (10,8), (11,8), (12,13), (12,14)]

theorem boundg34 : Universal (edge g34) 16 :=
  LeafCertificates.relabel g34 g9 ([0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 9, 8, 10]).get false (by decide) (by decide) (by exact @boundg9) (by decide)

def g33p0 : Rule (edge g33) :=
  labelled_rule g33 g34 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg34) (by exact @boundg2) (by decide) (by decide)

def g35 : Edges 11 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (8,10)]

theorem boundg35 : Universal (edge g35) 12 :=
  LeafCertificates.relabel g35 g24 ([0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]).get true (by decide) (by decide) (by exact @boundg24) (by decide)

noncomputable def a7roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g33) :=
  PortOrder.labelled g33 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g35 g2) (PortOrder.four_bounds g6 g2 g35 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg35) (by exact @boundg2))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g33.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g35 g2) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case39 : Universal (edge g33) 30 :=
  SingleCatalog.equal_score ([g33p0] : List (Rule (edge g33))).get a7 15 true (by decide) (by decide) (by decide)

def g36 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (11,9), (12,9), (13,0), (14,13), (15,13)]

def g37 : Edges 15 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (9,8), (10,8), (11,8), (13,12), (14,12)]

theorem boundg37 : Universal (edge g37) 16 :=
  LeafCertificates.relabel g37 g1 ([0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 9, 8, 10]).get false (by decide) (by decide) (by exact @boundg1) (by decide)

def g36p0 : Rule (edge g36) :=
  labelled_rule g36 g37 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg37) (by exact @boundg2) (by decide) (by decide)

def g38 : Edges 11 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (9,8), (10,8)]

theorem boundg38 : Universal (edge g38) 12 :=
  LeafCertificates.relabel g38 g27 ([0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]).get true (by decide) (by decide) (by exact @boundg27) (by decide)

noncomputable def a8roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g36) :=
  PortOrder.labelled g36 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g38 g2) (PortOrder.four_bounds g6 g2 g38 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg38) (by exact @boundg2))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g36.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g38 g2) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case40 : Universal (edge g36) 30 :=
  SingleCatalog.equal_score ([g36p0] : List (Rule (edge g36))).get a8 15 true (by decide) (by decide) (by decide)

def g39 : Edges 12 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (9,8), (10,8), (11,8)]

def g40 : Edges 8 := [(0,1), (2,1), (3,1), (5,4), (6,4), (7,4)]

theorem boundg40 : Universal (edge g40) 10 :=
  LeafCertificates.relabel g40 PortBatch.g541 ([0, 1, 2, 3, 5, 4, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg541) (by decide)

theorem boundg39 : Universal (edge g39) 14 :=
  combine_pieces g39 g3 g40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 10 (by exact @boundg3) (by exact @boundg40) (by decide) (by decide)

noncomputable def a9roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g36) :=
  PortOrder.labelled g36 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g30 g2 g39 g2) (PortOrder.four_bounds g30 g2 g39 g2 (by exact @boundg30) (by exact @boundg2) (by exact @boundg39) (by exact @boundg2))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g36.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g30 g2 g39 g2) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case41 : Universal (edge g36) 30 :=
  SingleCatalog.equal_score ([g36p0] : List (Rule (edge g36))).get a9 15 true (by decide) (by decide) (by decide)

def g41 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (9,12), (13,0), (14,13), (15,13)]

def g42 : Edges 15 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (8,10), (8,11), (13,12), (14,12)]

theorem boundg42 : Universal (edge g42) 16 :=
  LeafCertificates.relabel g42 g23 ([12, 11, 13, 14, 0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10]).get false (by decide) (by decide) (by exact @boundg23) (by decide)

def g41p0 : Rule (edge g41) :=
  labelled_rule g41 g42 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg42) (by exact @boundg2) (by decide) (by decide)

def g43 : Edges 12 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (8,10), (8,11)]

theorem boundg43 : Universal (edge g43) 14 :=
  LeafCertificates.relabel g43 g31 ([9, 8, 10, 11, 0, 1, 2, 3, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @boundg31) (by decide)

noncomputable def a10roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g41) :=
  PortOrder.labelled g41 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g30 g2 g43 g2) (PortOrder.four_bounds g30 g2 g43 g2 (by exact @boundg30) (by exact @boundg2) (by exact @boundg43) (by exact @boundg2))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g41.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g30 g2 g43 g2) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case42 : Universal (edge g41) 30 :=
  SingleCatalog.equal_score ([g41p0] : List (Rule (edge g41))).get a10 15 true (by decide) (by decide) (by decide)

def g44 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,9), (13,0), (13,14), (13,15)]

def g45 : Edges 15 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (10,8), (11,8), (12,13), (12,14)]

theorem boundg45 : Universal (edge g45) 16 :=
  LeafCertificates.relabel g45 g42 ([4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg42) (by decide)

def g44p0 : Rule (edge g44) :=
  labelled_rule g44 g45 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg45) (by exact @boundg2) (by decide) (by decide)

def g46 : Edges 11 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (8,10)]

theorem boundg46 : Universal (edge g46) 12 :=
  LeafCertificates.relabel g46 g21 ([0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]).get false (by decide) (by decide) (by exact @boundg21) (by decide)

noncomputable def a11roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g44) :=
  PortOrder.labelled g44 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g46 g2) (PortOrder.four_bounds g6 g2 g46 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg46) (by exact @boundg2))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g44.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g46 g2) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case43 : Universal (edge g44) 30 :=
  SingleCatalog.equal_score ([g44p0] : List (Rule (edge g44))).get a11 15 true (by decide) (by decide) (by decide)

def g47 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,9), (13,0), (14,13), (15,13)]

def g48 : Edges 15 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (10,8), (11,8), (13,12), (14,12)]

theorem boundg48 : Universal (edge g48) 16 :=
  LeafCertificates.relabel g48 g29 ([0, 1, 2, 3, 9, 8, 10, 11, 5, 4, 6, 7, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg29) (by decide)

def g47p0 : Rule (edge g47) :=
  labelled_rule g47 g48 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg48) (by exact @boundg2) (by decide) (by decide)

def g49 : Edges 11 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (10,8)]

theorem boundg49 : Universal (edge g49) 12 :=
  LeafCertificates.relabel g49 g46 ([4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg46) (by decide)

noncomputable def a12roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g47) :=
  PortOrder.labelled g47 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g49 g2) (PortOrder.four_bounds g6 g2 g49 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg49) (by exact @boundg2))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g47.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g49 g2) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case44 : Universal (edge g47) 30 :=
  SingleCatalog.equal_score ([g47p0] : List (Rule (edge g47))).get a12 15 true (by decide) (by decide) (by decide)

def g50 : Edges 12 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (10,8), (11,8)]

theorem boundg50 : Universal (edge g50) 14 :=
  LeafCertificates.relabel g50 g43 ([4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @boundg43) (by decide)

noncomputable def a13roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g47) :=
  PortOrder.labelled g47 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g30 g2 g50 g2) (PortOrder.four_bounds g30 g2 g50 g2 (by exact @boundg30) (by exact @boundg2) (by exact @boundg50) (by exact @boundg2))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g47.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g30 g2 g50 g2) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case45 : Universal (edge g47) 30 :=
  SingleCatalog.equal_score ([g47p0] : List (Rule (edge g47))).get a13 15 true (by decide) (by decide) (by decide)

def g51 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (9,12), (13,0), (14,13), (15,13)]

def g52 : Edges 15 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (8,10), (8,11), (13,12), (14,12)]

theorem boundg52 : Universal (edge g52) 16 :=
  LeafCertificates.relabel g52 g34 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg34) (by decide)

def g51p0 : Rule (edge g51) :=
  labelled_rule g51 g52 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg52) (by exact @boundg2) (by decide) (by decide)

def g53 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (8,10), (8,11)]

theorem boundg53 : Universal (edge g53) 14 :=
  LeafCertificates.relabel g53 g39 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @boundg39) (by decide)

noncomputable def a14roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a14 : PortOrder.Rule (edge g51) :=
  PortOrder.labelled g51 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g30 g2 g53 g2) (PortOrder.four_bounds g30 g2 g53 g2 (by exact @boundg30) (by exact @boundg2) (by exact @boundg53) (by exact @boundg2))
    a14roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g51.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g30 g2 g53 g2) p)) (a14roles e.1) (a14roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case46 : Universal (edge g51) 30 :=
  SingleCatalog.equal_score ([g51p0] : List (Rule (edge g51))).get a14 15 true (by decide) (by decide) (by decide)

def g54 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,9), (13,0), (13,14), (13,15)]

def g55 : Edges 15 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,8), (11,8), (12,13), (12,14)]

theorem boundg55 : Universal (edge g55) 16 :=
  LeafCertificates.relabel g55 g48 ([0, 1, 2, 3, 9, 8, 10, 11, 5, 4, 6, 7, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg48) (by decide)

def g54p0 : Rule (edge g54) :=
  labelled_rule g54 g55 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg55) (by exact @boundg2) (by decide) (by decide)

def g56 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (8,10)]

theorem boundg56 : Universal (edge g56) 12 :=
  LeafCertificates.relabel g56 g38 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg38) (by decide)

noncomputable def a15roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a15 : PortOrder.Rule (edge g54) :=
  PortOrder.labelled g54 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g56 g2) (PortOrder.four_bounds g6 g2 g56 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg56) (by exact @boundg2))
    a15roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g54.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g56 g2) p)) (a15roles e.1) (a15roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case47 : Universal (edge g54) 30 :=
  SingleCatalog.equal_score ([g54p0] : List (Rule (edge g54))).get a15 15 true (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.RootedPairs02
