import Sumner_EqualScore

namespace SumnerLocal.ThreeArmBounds.Pivot.RootedPairs01
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,13), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6), (10,1), (11,10), (12,10), (14,13), (15,13)]

def g1 : Edges 15 := [(0,12), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (10,9), (11,9), (13,12), (14,12)]

def g2 : Edges 0 := []

def g3 : Edges 4 := [(0,1), (2,1), (3,1)]

def g4 : Edges 11 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (9,8), (10,8)]

theorem boundg3 : Universal (edge g3) 6 :=
  LeafCertificates.relabel g3 PortPilot.g40 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g5 : Edges 4 := [(1,0), (2,0), (3,0)]

def g6 : Edges 7 := [(1,0), (2,0), (3,0), (5,4), (6,4)]

theorem boundg5 : Universal (edge g5) 6 :=
  LeafCertificates.relabel g5 g3 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg3) (by decide)

theorem boundg6 : Universal (edge g6) 8 :=
  LeafCertificates.relabel g6 PortBatch.g655 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg4 : Universal (edge g4) 12 :=
  combine_pieces g4 g5 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 16 :=
  combine_pieces g1 g3 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 1, .inl 2, .inl 3]).get
    6 12 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 0 :=
  LeafCertificates.relabel g2 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g7 : Edges 3 := []

def g8 : Edges 11 := [(0,8), (2,1), (3,1), (4,1), (6,5), (7,5), (9,8), (10,8)]

theorem boundg7 : Universal (edge g7) 3 :=
  LeafCertificates.relabel g7 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg8 : Universal (edge g8) 12 :=
  LeafCertificates.relabel g8 g4 ([5, 0, 1, 2, 3, 8, 9, 10, 4, 6, 7]).get false (by decide) (by decide) (by exact @boundg4) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g7 g2 g8 g2) (PortOrder.four_bounds g7 g2 g8 g2 (by exact @boundg7) (by exact @boundg2) (by exact @boundg8) (by exact @boundg2))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g7 g2 g8 g2) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case16 : Universal (edge g0) 30 :=
  SingleCatalog.equal_score ([g0p1] : List (Rule (edge g0))).get a0 15 true (by decide) (by decide) (by decide)

def g9 : Edges 2 := []

def g10 : Edges 12 := [(0,9), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (10,9), (11,9)]

theorem boundg9 : Universal (edge g9) 2 :=
  LeafCertificates.relabel g9 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

def g11 : Edges 8 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4)]

theorem boundg11 : Universal (edge g11) 10 :=
  LeafCertificates.relabel g11 PortBatch.g541 ([1, 0, 2, 3, 5, 4, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg541) (by decide)

theorem boundg10 : Universal (edge g10) 14 :=
  combine_pieces g10 g3 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3]).get
    6 10 (by exact @boundg3) (by exact @boundg11) (by decide) (by decide)

noncomputable def a1roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g9 g2 g10 g2) (PortOrder.four_bounds g9 g2 g10 g2 (by exact @boundg9) (by exact @boundg2) (by exact @boundg10) (by exact @boundg2))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g2 g10 g2) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case17 : Universal (edge g0) 30 :=
  SingleCatalog.equal_score ([g0p1] : List (Rule (edge g0))).get a1 15 true (by decide) (by decide) (by decide)

def g12 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (10,1), (11,10), (12,10), (13,0), (13,14), (13,15)]

def g13 : Edges 15 := [(1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (10,9), (11,9), (12,0), (12,13), (12,14)]

def g14 : Edges 4 := [(1,0), (1,2), (1,3)]

def g15 : Edges 11 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (9,8), (10,8)]

theorem boundg14 : Universal (edge g14) 6 :=
  LeafCertificates.relabel g14 g5 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg5) (by decide)

def g16 : Edges 4 := [(0,1), (0,2), (0,3)]

def g17 : Edges 7 := [(0,1), (0,2), (0,3), (5,4), (6,4)]

theorem boundg16 : Universal (edge g16) 6 :=
  LeafCertificates.relabel g16 g14 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg14) (by decide)

theorem boundg17 : Universal (edge g17) 8 :=
  LeafCertificates.relabel g17 PortBatch.g652 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem boundg15 : Universal (edge g15) 12 :=
  combine_pieces g15 g16 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg16) (by exact @boundg17) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 16 :=
  combine_pieces g13 g14 g15 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 1, .inl 2, .inl 3]).get
    6 12 (by exact @boundg14) (by exact @boundg15) (by decide) (by decide)

def g12p1 : Rule (edge g12) :=
  labelled_rule g12 g13 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg13) (by exact @boundg2) (by decide) (by decide)

def g18 : Edges 12 := [(1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (9,0), (9,10), (9,11)]

theorem boundg18 : Universal (edge g18) 14 :=
  LeafCertificates.relabel g18 g10 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @boundg10) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g12) :=
  PortOrder.labelled g12 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g9 g2 g18 g2) (PortOrder.four_bounds g9 g2 g18 g2 (by exact @boundg9) (by exact @boundg2) (by exact @boundg18) (by exact @boundg2))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g12.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g2 g18 g2) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case18 : Universal (edge g12) 30 :=
  SingleCatalog.equal_score ([g12p1] : List (Rule (edge g12))).get a2 15 true (by decide) (by decide) (by decide)

def g19 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,1), (10,11), (10,12), (13,0), (13,14), (13,15)]

def g20 : Edges 15 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (9,10), (9,11), (12,0), (12,13), (12,14)]

def g21 : Edges 11 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,9), (8,10)]

def g22 : Edges 7 := [(1,0), (2,0), (3,0), (4,5), (4,6)]

theorem boundg22 : Universal (edge g22) 8 :=
  LeafCertificates.relabel g22 g17 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg17) (by decide)

theorem boundg21 : Universal (edge g21) 12 :=
  combine_pieces g21 g16 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg16) (by exact @boundg22) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 16 :=
  combine_pieces g20 g14 g21 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 1, .inl 2, .inl 3]).get
    6 12 (by exact @boundg14) (by exact @boundg21) (by decide) (by decide)

def g19p1 : Rule (edge g19) :=
  labelled_rule g19 g20 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg20) (by exact @boundg2) (by decide) (by decide)

def g23 : Edges 11 := [(1,2), (1,3), (1,4), (5,6), (5,7), (8,0), (8,9), (8,10)]

theorem boundg23 : Universal (edge g23) 12 :=
  LeafCertificates.relabel g23 g8 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg8) (by decide)

noncomputable def a3roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g19) :=
  PortOrder.labelled g19 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g7 g2 g23 g2) (PortOrder.four_bounds g7 g2 g23 g2 (by exact @boundg7) (by exact @boundg2) (by exact @boundg23) (by exact @boundg2))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g19.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g7 g2 g23 g2) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case19 : Universal (edge g19) 30 :=
  SingleCatalog.equal_score ([g19p1] : List (Rule (edge g19))).get a3 15 true (by decide) (by decide) (by decide)

def g24 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,1), (11,10), (12,10), (13,0), (13,14), (13,15)]

def g25 : Edges 15 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (10,9), (11,9), (12,0), (12,13), (12,14)]

def g26 : Edges 11 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (9,8), (10,8)]

theorem boundg26 : Universal (edge g26) 12 :=
  LeafCertificates.relabel g26 g21 ([4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg21) (by decide)

theorem boundg25 : Universal (edge g25) 16 :=
  combine_pieces g25 g14 g26 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 1, .inl 2, .inl 3]).get
    6 12 (by exact @boundg14) (by exact @boundg26) (by decide) (by decide)

def g24p1 : Rule (edge g24) :=
  labelled_rule g24 g25 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg25) (by exact @boundg2) (by decide) (by decide)

def g27 : Edges 11 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,0), (8,9), (8,10)]

theorem boundg27 : Universal (edge g27) 12 :=
  LeafCertificates.relabel g27 g15 ([1, 4, 5, 6, 7, 8, 9, 10, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg15) (by decide)

noncomputable def a4roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g24) :=
  PortOrder.labelled g24 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g7 g2 g27 g2) (PortOrder.four_bounds g7 g2 g27 g2 (by exact @boundg7) (by exact @boundg2) (by exact @boundg27) (by exact @boundg2))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g24.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g7 g2 g27 g2) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case20 : Universal (edge g24) 30 :=
  SingleCatalog.equal_score ([g24p1] : List (Rule (edge g24))).get a4 15 true (by decide) (by decide) (by decide)

def g28 : Edges 12 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11)]

def g29 : Edges 8 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4)]

theorem boundg29 : Universal (edge g29) 10 :=
  LeafCertificates.relabel g29 PendantCorners06.g116 ([1, 2, 3, 4, 0, 5, 6, 7]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg116) (by decide)

theorem boundg28 : Universal (edge g28) 14 :=
  combine_pieces g28 g14 g29 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3]).get
    6 10 (by exact @boundg14) (by exact @boundg29) (by decide) (by decide)

noncomputable def a5roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g24) :=
  PortOrder.labelled g24 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g9 g2 g28 g2) (PortOrder.four_bounds g9 g2 g28 g2 (by exact @boundg9) (by exact @boundg2) (by exact @boundg28) (by exact @boundg2))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g24.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g2 g28 g2) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case21 : Universal (edge g24) 30 :=
  SingleCatalog.equal_score ([g24p1] : List (Rule (edge g24))).get a5 15 true (by decide) (by decide) (by decide)

def g30 : Edges 16 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6), (10,1), (10,11), (10,12), (13,0), (13,14), (13,15)]

def g31 : Edges 15 := [(2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (9,10), (9,11), (12,0), (12,13), (12,14)]

theorem boundg31 : Universal (edge g31) 16 :=
  LeafCertificates.relabel g31 g25 ([6, 12, 0, 13, 14, 1, 2, 3, 4, 9, 10, 11, 5, 7, 8]).get true (by decide) (by decide) (by exact @boundg25) (by decide)

def g30p1 : Rule (edge g30) :=
  labelled_rule g30 g31 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg31) (by exact @boundg2) (by decide) (by decide)

def g32 : Edges 11 := [(2,1), (3,1), (4,1), (5,6), (5,7), (8,0), (8,9), (8,10)]

theorem boundg32 : Universal (edge g32) 12 :=
  LeafCertificates.relabel g32 g26 ([5, 0, 1, 2, 3, 8, 9, 10, 4, 6, 7]).get true (by decide) (by decide) (by exact @boundg26) (by decide)

noncomputable def a6roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g30) :=
  PortOrder.labelled g30 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g7 g2 g32 g2) (PortOrder.four_bounds g7 g2 g32 g2 (by exact @boundg7) (by exact @boundg2) (by exact @boundg32) (by exact @boundg2))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g30.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g7 g2 g32 g2) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case22 : Universal (edge g30) 30 :=
  SingleCatalog.equal_score ([g30p1] : List (Rule (edge g30))).get a6 15 true (by decide) (by decide) (by decide)

noncomputable def a7roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g30) :=
  PortOrder.labelled g30 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g7 g2 g32 g2) (PortOrder.four_bounds g7 g2 g32 g2 (by exact @boundg7) (by exact @boundg2) (by exact @boundg32) (by exact @boundg2))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g30.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g7 g2 g32 g2) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case23 : Universal (edge g30) 30 :=
  SingleCatalog.equal_score ([g30p1] : List (Rule (edge g30))).get a7 15 true (by decide) (by decide) (by decide)

def g33 : Edges 16 := [(1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9), (10,0), (10,11), (10,15), (12,11), (13,11), (14,11)]

def g34 : Edges 15 := [(1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9), (11,10), (12,10), (13,10)]

def g35 : Edges 10 := [(1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9)]

def g36 : Edges 5 := [(1,0), (2,0), (3,0)]

def g37 : Edges 6 := [(1,0), (1,2), (2,3), (2,4), (2,5)]

def g38 : Edges 2 := [(1,0)]

theorem boundg38 : Universal (edge g38) 2 :=
  LeafCertificates.relabel g38 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g37p2 : Rule (edge g37) :=
  labelled_rule g37 g38 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    2 3 (by exact @boundg38) (by exact @boundg7) (by decide) (by decide)

def g39 : Edges 5 := [(1,2), (1,3), (1,4)]

theorem boundg39 : Universal (edge g39) 6 :=
  LeafCertificates.relabel g39 PortBatch.g446 ([0, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

def g37p1 : Rule (edge g37) :=
  labelled_rule g37 g2 g39 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 6 (by exact @boundg2) (by exact @boundg39) (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 8 :=
  by_window ([g37p2, g37p1] : List (Rule (edge g37))).get 8 0 3 (by decide) (by decide)

def g35p2 : Rule (edge g35) :=
  labelled_rule g35 g37 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg37) (by exact @boundg7) (by decide) (by decide)

def g40 : Edges 9 := [(1,0), (1,2), (1,5), (2,3), (2,4), (5,6), (5,7), (5,8)]

def g41 : Edges 5 := [(1,0), (1,2), (2,3), (2,4)]

theorem boundg41 : Universal (edge g41) 5 :=
  LeafCertificates.relabel g41 PortBatch.g358 ([2, 1, 0, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

def g40p5 : Rule (edge g40) :=
  labelled_rule g40 g41 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    5 3 (by exact @boundg41) (by exact @boundg7) (by decide) (by decide)

def g42 : Edges 8 := [(1,0), (1,2), (1,5), (2,3), (2,4), (5,6), (5,7)]

def g42p2 : Rule (edge g42) :=
  labelled_rule g42 g41 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg41) (by exact @boundg9) (by decide) (by decide)

def g43 : Edges 7 := [(1,0), (1,2), (1,4), (2,3), (4,5), (4,6)]

theorem boundg43 : Universal (edge g43) 8 :=
  LeafCertificates.relabel g43 PortBatch.g765 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg765) (by decide)

def g42p3 : Rule (edge g42) :=
  labelled_rule g42 g43 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg43) (by exact @boundg2) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 10 :=
  by_window ([g42p2, g42p3] : List (Rule (edge g42))).get 10 5 0 (by decide) (by decide)

def g40p6 : Rule (edge g40) :=
  labelled_rule g40 g42 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7]).get
    10 0 (by exact @boundg42) (by exact @boundg2) (by decide) (by decide)

def g40p2 : Rule (edge g40) :=
  labelled_rule g40 g37 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg37) (by exact @boundg9) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 12 :=
  by_window ([g40p5, g40p6, g40p2] : List (Rule (edge g40))).get 12 5 0 (by decide) (by decide)

def g35p3 : Rule (edge g35) :=
  labelled_rule g35 g40 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg40) (by exact @boundg2) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 16 :=
  by_window ([g35p2, g35p3] : List (Rule (edge g35))).get 16 8 0 (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 6 :=
  LeafCertificates.relabel g36 g39 ([1, 2, 3, 4, 0]).get true (by decide) (by decide) (by exact @boundg39) (by decide)

theorem boundg34 : Universal (edge g34) 16 :=
  combine_pieces g34 g35 g36 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    16 6 (by exact @boundg35) (by exact @boundg36) (by decide) (by decide)

def g33p10 : Rule (edge g33) :=
  labelled_rule g33 g2 g34 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg2) (by exact @boundg34) (by decide) (by decide)

def g44 : Edges 11 := [(1,2), (1,3), (1,4), (5,0), (5,6), (5,10), (7,6), (8,6), (9,6)]

def g45 : Edges 7 := [(1,0), (1,2), (1,6), (3,2), (4,2), (5,2)]

theorem boundg45 : Universal (edge g45) 12 :=
  LeafCertificates.relabel g45 PortBatch.g540 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg540) (by decide)

theorem boundg44 : Universal (edge g44) 13 :=
  combine_pieces g44 g45 g16 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @boundg45) (by exact @boundg16) (by decide) (by decide)

noncomputable def a8roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 0 3) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,true),(0 : Fin 3)⟩, .inr ⟨(true,true),(1 : Fin 3)⟩, .inr ⟨(true,true),(2 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g33) :=
  PortOrder.labelled g33 (PortOrder.four 0 11 0 3) (PortOrder.four 0 13 0 3) (PortOrder.four 0 13 0 14)
    (PortOrder.forests g2 g44 g2 g7) (PortOrder.four_bounds g2 g44 g2 g7 (by exact @boundg2) (by exact @boundg44) (by exact @boundg2) (by exact @boundg7))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g33.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g44 g2 g7) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case24 : Universal (edge g33) 30 :=
  SingleCatalog.equal_score ([g33p10] : List (Rule (edge g33))).get a8 15 false (by decide) (by decide) (by decide)

noncomputable def a9roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 0 3) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inl true, .inr ⟨(true,true),(0 : Fin 3)⟩, .inr ⟨(true,true),(1 : Fin 3)⟩, .inr ⟨(true,true),(2 : Fin 3)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g33) :=
  PortOrder.labelled g33 (PortOrder.four 0 11 0 3) (PortOrder.four 0 13 0 3) (PortOrder.four 0 13 0 14)
    (PortOrder.forests g2 g44 g2 g7) (PortOrder.four_bounds g2 g44 g2 g7 (by exact @boundg2) (by exact @boundg44) (by exact @boundg2) (by exact @boundg7))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g33.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g44 g2 g7) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case25 : Universal (edge g33) 30 :=
  SingleCatalog.equal_score ([g33p10] : List (Rule (edge g33))).get a9 15 false (by decide) (by decide) (by decide)

def g46 : Edges 16 := [(1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (7,6), (8,6), (9,6), (10,0), (10,11), (10,15), (12,11), (13,11), (14,11)]

def g47 : Edges 15 := [(1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (7,6), (8,6), (9,6), (11,10), (12,10), (13,10)]

def g48 : Edges 10 := [(1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (7,6), (8,6), (9,6)]

def g49 : Edges 1 := []

theorem boundg49 : Universal (edge g49) 1 :=
  LeafCertificates.relabel g49 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 10 → ℕ := ([0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g48) 16 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g48) middle0grade 16 7 9 {2}
    [(1,2,false,0), (3,2,true,0), (6,1,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (0,1,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g48) (edge g49) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g50 : Edges 9 := [(1,0), (1,2), (2,3), (2,4), (2,5)]

theorem boundg50 : Universal (edge g50) 9 :=
  combine_pieces g50 g37 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    8 3 (by exact @boundg37) (by exact @boundg7) (by decide) (by decide)

def g48p6 : Rule (edge g48) :=
  labelled_rule g48 g50 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg50) (by exact @boundg2) (by decide) (by decide)

def g51 : Edges 9 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,5)]

def g52 : Edges 5 := [(2,1), (3,1), (4,1)]

theorem boundg52 : Universal (edge g52) 6 :=
  LeafCertificates.relabel g52 g36 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @boundg36) (by decide)

theorem boundg51 : Universal (edge g51) 10 :=
  combine_pieces g51 g16 g52 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 6 (by exact @boundg16) (by exact @boundg52) (by decide) (by decide)

def g48p1 : Rule (edge g48) :=
  labelled_rule g48 g2 g51 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg2) (by exact @boundg51) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 16 :=
  ScoreSeed.by_scores ([g48p6, g48p1] : List (Rule (edge g48))).get 16 7 9 (by decide) middle0

theorem boundg47 : Universal (edge g47) 16 :=
  combine_pieces g47 g48 g36 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    16 6 (by exact @boundg48) (by exact @boundg36) (by decide) (by decide)

def g46p10 : Rule (edge g46) :=
  labelled_rule g46 g2 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg2) (by exact @boundg47) (by decide) (by decide)

def g53 : Edges 11 := [(2,1), (3,1), (4,1), (5,0), (5,6), (5,10), (7,6), (8,6), (9,6)]

theorem boundg53 : Universal (edge g53) 13 :=
  combine_pieces g53 g45 g5 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @boundg45) (by exact @boundg5) (by decide) (by decide)

noncomputable def a10roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 0 3) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,true),(0 : Fin 3)⟩, .inr ⟨(true,true),(1 : Fin 3)⟩, .inr ⟨(true,true),(2 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g46) :=
  PortOrder.labelled g46 (PortOrder.four 0 11 0 3) (PortOrder.four 0 13 0 3) (PortOrder.four 0 13 0 14)
    (PortOrder.forests g2 g53 g2 g7) (PortOrder.four_bounds g2 g53 g2 g7 (by exact @boundg2) (by exact @boundg53) (by exact @boundg2) (by exact @boundg7))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g46.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g53 g2 g7) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case26 : Universal (edge g46) 30 :=
  SingleCatalog.equal_score ([g46p10] : List (Rule (edge g46))).get a10 15 false (by decide) (by decide) (by decide)

def g54 : Edges 16 := [(0,1), (0,6), (0,11), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,12), (11,13), (11,14), (15,0)]

def g55 : Edges 14 := [(1,0), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8), (6,9), (10,11), (10,12), (10,13)]

def g56 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

def g57 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8)]

theorem boundg56 : Universal (edge g56) 8 :=
  LeafCertificates.relabel g56 PortBatch.g84 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg57 : Universal (edge g57) 11 :=
  LeafCertificates.relabel g57 PendantCorners07.g32 ([5, 4, 6, 7, 8, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PendantCorners07.boundg32) (by decide)

theorem boundg55 : Universal (edge g55) 16 :=
  combine_pieces g55 g56 g57 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 11 (by exact @boundg56) (by exact @boundg57) (by decide) (by decide)

def g54p0 : Rule (edge g54) :=
  labelled_rule g54 g49 g55 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
    1 16 (by exact @boundg49) (by exact @boundg55) (by decide) (by decide)

def g58 : Edges 15 := [(0,1), (0,5), (0,10), (6,5), (6,7), (6,8), (6,9), (10,11), (10,12), (10,13), (14,0)]

def g59 : Edges 12 := [(0,1), (0,2), (0,7), (3,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,0)]

noncomputable def middle1grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g59) 19 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g59) middle1grade 19 7 10 {7}
    [(0,7,false,0), (1,0,true,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g59) (edge g49) middle1grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g60 : Edges 11 := [(0,1), (0,2), (0,6), (6,7), (6,8), (6,9), (10,0)]

def g61 : Edges 8 := [(0,1), (0,2), (0,3), (3,4), (3,5), (3,6), (7,0)]

def g62 : Edges 6 := [(2,3), (2,4), (2,5)]

theorem boundg62 : Universal (edge g62) 6 :=
  LeafCertificates.relabel g62 PendantCases.g171 ([4, 5, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PendantCases.boundg171) (by decide)

def g61p0 : Rule (edge g61) :=
  labelled_rule g61 g49 g62 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg49) (by exact @boundg62) (by decide) (by decide)

def g63 : Edges 4 := [(0,1), (0,2), (3,0)]

theorem boundg63 : Universal (edge g63) 5 :=
  LeafCertificates.relabel g63 PortPilot.g16 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

def g61p3 : Rule (edge g61) :=
  labelled_rule g61 g63 g7 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3]).get
    5 3 (by exact @boundg63) (by exact @boundg7) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 11 :=
  by_window ([g61p0, g61p3] : List (Rule (edge g61))).get 11 1 3 (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 11 :=
  combine_pieces g60 g61 g7 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg61) (by exact @boundg7) (by decide) (by decide)

def g59p3 : Rule (edge g59) :=
  labelled_rule g59 g2 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg2) (by exact @boundg60) (by decide) (by decide)

def g64 : Edges 11 := [(0,1), (0,6), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9), (10,0)]

def g65 : Edges 7 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0)]

theorem boundg65 : Universal (edge g65) 9 :=
  LeafCertificates.relabel g65 PendantCorners07.g48 ([0, 6, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCorners07.boundg48) (by decide)

theorem boundg64 : Universal (edge g64) 13 :=
  combine_pieces g64 g65 g16 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 6 (by exact @boundg65) (by exact @boundg16) (by decide) (by decide)

def g59p2 : Rule (edge g59) :=
  labelled_rule g59 g64 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg64) (by exact @boundg2) (by decide) (by decide)

def g66 : Edges 8 := [(0,1), (0,2), (3,2), (3,4), (3,5), (3,6), (7,0)]

theorem boundg66 : Universal (edge g66) 12 :=
  LeafCertificates.relabel g66 PortBatch.g364 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg364) (by decide)

def g59p7 : Rule (edge g59) :=
  labelled_rule g59 g66 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7]).get
    12 3 (by exact @boundg66) (by exact @boundg7) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 19 :=
  ScoreSeed.by_scores ([g59p3, g59p2, g59p7] : List (Rule (edge g59))).get 19 7 10 (by decide) middle1

theorem boundg58 : Universal (edge g58) 19 :=
  combine_pieces g58 g59 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 3 (by exact @boundg59) (by exact @boundg7) (by decide) (by decide)

def g54p2 : Rule (edge g54) :=
  labelled_rule g54 g2 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @boundg2) (by exact @boundg58) (by decide) (by decide)

def g67 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8), (6,9)]

theorem boundg67 : Universal (edge g67) 13 :=
  LeafCertificates.relabel g67 PendantCases.g95 ([1, 0, 2, 3, 4, 6, 5, 7, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg95) (by decide)

noncomputable def a11roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 10 0 3) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 10)⟩, .inr ⟨(false,true),(1 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 10)⟩, .inr ⟨(false,true),(5 : Fin 10)⟩, .inr ⟨(false,true),(6 : Fin 10)⟩, .inr ⟨(false,true),(7 : Fin 10)⟩, .inr ⟨(false,true),(8 : Fin 10)⟩, .inr ⟨(false,true),(9 : Fin 10)⟩, .inl true, .inr ⟨(true,true),(0 : Fin 3)⟩, .inr ⟨(true,true),(1 : Fin 3)⟩, .inr ⟨(true,true),(2 : Fin 3)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g54) :=
  PortOrder.labelled g54 (PortOrder.four 1 10 0 3) (PortOrder.four 1 13 0 3) (PortOrder.four 1 14 0 14)
    (PortOrder.forests g49 g67 g2 g7) (PortOrder.four_bounds g49 g67 g2 g7 (by exact @boundg49) (by exact @boundg67) (by exact @boundg2) (by exact @boundg7))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g54.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g49 g67 g2 g7) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case27 : Universal (edge g54) 30 :=
  SingleCatalog.equal_score ([g54p0, g54p2] : List (Rule (edge g54))).get a11 15 false (by decide) (by decide) (by decide)

def g68 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (11,10), (12,10), (13,0), (14,13), (15,13)]

def g69 : Edges 15 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (10,9), (11,9), (13,12), (14,12)]

theorem boundg69 : Universal (edge g69) 16 :=
  LeafCertificates.relabel g69 g1 ([2, 1, 3, 4, 6, 5, 7, 8, 0, 12, 13, 14, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg1) (by decide)

def g68p0 : Rule (edge g68) :=
  labelled_rule g68 g69 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg69) (by exact @boundg2) (by decide) (by decide)

def g70 : Edges 12 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (8,9), (10,9), (11,9)]

theorem boundg70 : Universal (edge g70) 14 :=
  LeafCertificates.relabel g70 g18 ([2, 1, 3, 4, 6, 5, 7, 8, 0, 9, 10, 11]).get true (by decide) (by decide) (by exact @boundg18) (by decide)

noncomputable def a12roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g68) :=
  PortOrder.labelled g68 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g9 g2 g70 g2) (PortOrder.four_bounds g9 g2 g70 g2 (by exact @boundg9) (by exact @boundg2) (by exact @boundg70) (by exact @boundg2))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g68.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g2 g70 g2) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case28 : Universal (edge g68) 30 :=
  SingleCatalog.equal_score ([g68p0] : List (Rule (edge g68))).get a12 15 true (by decide) (by decide) (by decide)

def g71 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (10,11), (10,12), (13,0), (14,13), (15,13)]

def g72 : Edges 15 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (9,8), (9,10), (9,11), (13,12), (14,12)]

theorem boundg72 : Universal (edge g72) 16 :=
  LeafCertificates.relabel g72 g20 ([2, 1, 3, 4, 0, 12, 13, 14, 6, 5, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @boundg20) (by decide)

def g71p0 : Rule (edge g71) :=
  labelled_rule g71 g72 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg72) (by exact @boundg2) (by decide) (by decide)

def g73 : Edges 12 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5), (9,8), (9,10), (9,11)]

theorem boundg73 : Universal (edge g73) 14 :=
  LeafCertificates.relabel g73 g28 ([2, 1, 3, 4, 0, 9, 10, 11, 6, 5, 7, 8]).get true (by decide) (by decide) (by exact @boundg28) (by decide)

noncomputable def a13roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g71) :=
  PortOrder.labelled g71 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g9 g2 g73 g2) (PortOrder.four_bounds g9 g2 g73 g2 (by exact @boundg9) (by exact @boundg2) (by exact @boundg73) (by exact @boundg2))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g71.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g2 g73 g2) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case29 : Universal (edge g71) 30 :=
  SingleCatalog.equal_score ([g71p0] : List (Rule (edge g71))).get a13 15 true (by decide) (by decide) (by decide)

def g74 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (10,12), (13,0), (14,13), (15,13)]

def g75 : Edges 15 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (9,10), (9,11), (13,12), (14,12)]

theorem boundg75 : Universal (edge g75) 16 :=
  LeafCertificates.relabel g75 g31 ([0, 12, 13, 14, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @boundg31) (by decide)

def g74p0 : Rule (edge g74) :=
  labelled_rule g74 g75 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg75) (by exact @boundg2) (by decide) (by decide)

def g76 : Edges 12 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (9,10), (9,11)]

theorem boundg76 : Universal (edge g76) 14 :=
  LeafCertificates.relabel g76 g73 ([8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg73) (by decide)

noncomputable def a14roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a14 : PortOrder.Rule (edge g74) :=
  PortOrder.labelled g74 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g9 g2 g76 g2) (PortOrder.four_bounds g9 g2 g76 g2 (by exact @boundg9) (by exact @boundg2) (by exact @boundg76) (by exact @boundg2))
    a14roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g74.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g2 g76 g2) p)) (a14roles e.1) (a14roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case30 : Universal (edge g74) 30 :=
  SingleCatalog.equal_score ([g74p0] : List (Rule (edge g74))).get a14 15 true (by decide) (by decide) (by decide)

def g77 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (10,12), (13,0), (14,13), (15,13)]

def g78 : Edges 15 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (9,10), (9,11), (13,12), (14,12)]

theorem boundg78 : Universal (edge g78) 16 :=
  LeafCertificates.relabel g78 g13 ([0, 12, 13, 14, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg13) (by decide)

def g77p0 : Rule (edge g77) :=
  labelled_rule g77 g78 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg78) (by exact @boundg2) (by decide) (by decide)

def g79 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (9,10), (9,11)]

theorem boundg79 : Universal (edge g79) 14 :=
  LeafCertificates.relabel g79 g70 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @boundg70) (by decide)

noncomputable def a15roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a15 : PortOrder.Rule (edge g77) :=
  PortOrder.labelled g77 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g9 g2 g79 g2) (PortOrder.four_bounds g9 g2 g79 g2 (by exact @boundg9) (by exact @boundg2) (by exact @boundg79) (by exact @boundg2))
    a15roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g77.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g2 g79 g2) p)) (a15roles e.1) (a15roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case31 : Universal (edge g77) 30 :=
  SingleCatalog.equal_score ([g77p0] : List (Rule (edge g77))).get a15 15 true (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.RootedPairs01
