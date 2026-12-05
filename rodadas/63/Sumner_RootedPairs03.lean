import Sumner_EqualScore

namespace SumnerLocal.ThreeArmBounds.Pivot.RootedPairs03
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,9), (13,0), (14,13), (15,13)]

def g1 : Edges 15 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,8), (11,8), (13,12), (14,12)]

def g2 : Edges 0 := []

def g3 : Edges 4 := [(1,0), (1,2), (1,3)]

def g4 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,4), (9,8), (10,8)]

theorem boundg3 : Universal (edge g3) 6 :=
  LeafCertificates.relabel g3 PortPilot.g40 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g5 : Edges 7 := [(1,0), (2,0), (3,0), (5,4), (6,4)]

theorem boundg5 : Universal (edge g5) 8 :=
  LeafCertificates.relabel g5 PortBatch.g655 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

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

def g7 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,8)]

theorem boundg6 : Universal (edge g6) 3 :=
  LeafCertificates.relabel g6 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g8 : Edges 7 := [(1,0), (1,2), (1,3), (5,4), (6,4)]

theorem boundg8 : Universal (edge g8) 8 :=
  LeafCertificates.relabel g8 PortBatch.g652 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem boundg7 : Universal (edge g7) 12 :=
  combine_pieces g7 g3 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg3) (by exact @boundg8) (by decide) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g7 g2) (PortOrder.four_bounds g6 g2 g7 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg7) (by exact @boundg2))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g7 g2) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case48 : Universal (edge g0) 30 :=
  SingleCatalog.equal_score ([g0p0] : List (Rule (edge g0))).get a0 15 true (by decide) (by decide) (by decide)

def g9 : Edges 2 := []

def g10 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,8), (11,8)]

theorem boundg9 : Universal (edge g9) 2 :=
  LeafCertificates.relabel g9 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

def g11 : Edges 8 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,4)]

theorem boundg11 : Universal (edge g11) 10 :=
  LeafCertificates.relabel g11 PendantCorners06.g116 ([2, 1, 3, 4, 0, 5, 6, 7]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg116) (by decide)

theorem boundg10 : Universal (edge g10) 14 :=
  combine_pieces g10 g3 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 10 (by exact @boundg3) (by exact @boundg11) (by decide) (by decide)

noncomputable def a1roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g9 g2 g10 g2) (PortOrder.four_bounds g9 g2 g10 g2 (by exact @boundg9) (by exact @boundg2) (by exact @boundg10) (by exact @boundg2))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g2 g10 g2) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case49 : Universal (edge g0) 30 :=
  SingleCatalog.equal_score ([g0p0] : List (Rule (edge g0))).get a1 15 true (by decide) (by decide) (by decide)

def g12 : Edges 16 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (14,12), (15,12)]

def g13 : Edges 15 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,7), (7,8), (7,9), (7,10), (11,6), (12,11), (13,11), (14,11)]

def g14 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5)]

def g15 : Edges 6 := [(1,0), (1,2), (3,1), (4,1), (5,1)]

def g16 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg16 : Universal (edge g16) 7 :=
  LeafCertificates.relabel g16 PortPilot.g3 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

def g14p1 : Rule (edge g14) :=
  labelled_rule g14 g16 g6 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 3 (by exact @boundg16) (by exact @boundg6) (by decide) (by decide)

def g17 : Edges 5 := [(0,1), (1,2), (1,3), (1,4)]

theorem boundg17 : Universal (edge g17) 7 :=
  LeafCertificates.relabel g17 g16 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg16) (by decide)

def g14p5 : Rule (edge g14) :=
  labelled_rule g14 g6 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 7 (by exact @boundg6) (by exact @boundg17) (by decide) (by decide)

def g18 : Edges 4 := [(1,0), (2,0), (3,0)]

def g19 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg18 : Universal (edge g18) 6 :=
  LeafCertificates.relabel g18 g3 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg3) (by decide)

theorem boundg19 : Universal (edge g19) 6 :=
  LeafCertificates.relabel g19 g18 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg18) (by decide)

def g14p0 : Rule (edge g14) :=
  labelled_rule g14 g18 g19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 6 (by exact @boundg18) (by exact @boundg19) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 13 :=
  by_window ([g14p1, g14p5, g14p0] : List (Rule (edge g14))).get 13 3 3 (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 9 :=
  LeafCertificates.relabel g15 PortBatch.g379 ([4, 1, 5, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg13 : Universal (edge g13) 18 :=
  combine_pieces g13 g14 g15 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 9 (by exact @boundg14) (by exact @boundg15) (by decide) (by decide)

def g12p0 : Rule (edge g12) :=
  labelled_rule g12 g13 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    18 0 (by exact @boundg13) (by exact @boundg2) (by decide) (by decide)

def g20 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10)]

def g21 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2)]

theorem boundg21 : Universal (edge g21) 9 :=
  LeafCertificates.relabel g21 PortBatch.g114 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

theorem boundg20 : Universal (edge g20) 13 :=
  combine_pieces g20 g21 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg21) (by exact @boundg19) (by decide) (by decide)

def g12p7 : Rule (edge g12) :=
  labelled_rule g12 g18 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg18) (by exact @boundg20) (by decide) (by decide)

def g22 : Edges 12 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (8,7), (9,8), (10,8), (11,8)]

def g23 : Edges 8 := [(1,0), (3,0), (4,3), (5,4), (6,4), (7,4)]

def g24 : Edges 7 := [(1,0), (2,0), (3,2), (4,3), (5,3), (6,3)]

def g25 : Edges 1 := []

def g26 : Edges 3 := [(1,0), (2,0)]

theorem boundg26 : Universal (edge g26) 4 :=
  LeafCertificates.relabel g26 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

def g24p3 : Rule (edge g24) :=
  labelled_rule g24 g6 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg6) (by exact @boundg26) (by decide) (by decide)

def g27 : Edges 2 := [(1,0)]

theorem boundg27 : Universal (edge g27) 2 :=
  LeafCertificates.relabel g27 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g24p2 : Rule (edge g24) :=
  labelled_rule g24 g18 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 2 (by exact @boundg18) (by exact @boundg27) (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 10 :=
  by_window ([g24p3, g24p2] : List (Rule (edge g24))).get 10 3 2 (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 1 :=
  LeafCertificates.relabel g25 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

theorem boundg23 : Universal (edge g23) 10 :=
  combine_pieces g23 g24 g25 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 1 (by exact @boundg24) (by exact @boundg25) (by decide) (by decide)

def g22p2 : Rule (edge g22) :=
  labelled_rule g22 g6 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @boundg6) (by exact @boundg23) (by decide) (by decide)

def g28 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,0), (7,6), (8,7), (9,7), (10,7)]

def g28p2 : Rule (edge g28) :=
  labelled_rule g28 g9 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 10 (by exact @boundg9) (by exact @boundg23) (by decide) (by decide)

def g29 : Edges 10 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,0), (7,6), (8,7), (9,7)]

def g30 : Edges 7 := [(1,0), (3,0), (4,3), (5,4), (6,4)]

def g31 : Edges 6 := [(1,0), (2,0), (3,2), (4,3), (5,3)]

def g32 : Edges 5 := [(1,0), (2,0), (3,2), (4,3)]

theorem boundg32 : Universal (edge g32) 5 :=
  PortSmall.certified g32 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 4, 3, 2]).get, ([4, 0, 3, 2, 1]).get, ([0, 4, 3, 2, 1]).get, ([3, 2, 0, 4, 1]).get] (by decide) (by decide) (by decide)

def g31p4 : Rule (edge g31) :=
  labelled_rule g31 g2 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg2) (by exact @boundg32) (by decide) (by decide)

def g31p3 : Rule (edge g31) :=
  labelled_rule g31 g9 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg26) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 8 :=
  by_window ([g31p4, g31p3] : List (Rule (edge g31))).get 8 0 4 (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 8 :=
  combine_pieces g30 g31 g25 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg31) (by exact @boundg25) (by decide) (by decide)

def g29p2 : Rule (edge g29) :=
  labelled_rule g29 g9 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 8 (by exact @boundg9) (by exact @boundg30) (by decide) (by decide)

def g33 : Edges 9 := [(1,0), (2,1), (2,3), (4,2), (5,0), (6,5), (7,6), (8,6)]

def g34 : Edges 3 := [(0,1), (2,0)]

def g35 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg34 : Universal (edge g34) 3 :=
  LeafCertificates.relabel g34 PortPilot.g22 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

theorem boundg35 : Universal (edge g35) 6 :=
  LeafCertificates.relabel g35 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

def g33p1 : Rule (edge g33) :=
  labelled_rule g33 g34 g35 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 6 (by exact @boundg34) (by exact @boundg35) (by decide) (by decide)

def g33p2 : Rule (edge g33) :=
  labelled_rule g33 g25 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 8 (by exact @boundg25) (by exact @boundg30) (by decide) (by decide)

def g36 : Edges 5 := [(1,0), (2,1), (2,3), (4,2)]

theorem boundg36 : Universal (edge g36) 5 :=
  LeafCertificates.relabel g36 PortPilot.g20 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

def g33p5 : Rule (edge g33) :=
  labelled_rule g33 g26 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg26) (by exact @boundg36) (by decide) (by decide)

def g37 : Edges 6 := [(1,0), (2,1), (2,3), (4,2), (5,0)]

def g37p1 : Rule (edge g37) :=
  labelled_rule g37 g34 g27 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1)]).get
    3 2 (by exact @boundg34) (by exact @boundg27) (by decide) (by decide)

def g38 : Edges 4 := [(1,0), (3,0)]

theorem boundg38 : Universal (edge g38) 4 :=
  LeafCertificates.relabel g38 PortBatch.g550 ([1, 2, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

def g37p2 : Rule (edge g37) :=
  labelled_rule g37 g25 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg25) (by exact @boundg38) (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 7 :=
  by_window ([g37p1, g37p2] : List (Rule (edge g37))).get 7 1 2 (by decide) (by decide)

def g33p6 : Rule (edge g33) :=
  labelled_rule g33 g9 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 7 (by exact @boundg9) (by exact @boundg37) (by decide) (by decide)

def g39 : Edges 8 := [(1,0), (2,1), (2,3), (4,2), (5,0), (6,5), (7,6)]

def g40 : Edges 4 := [(1,0), (2,1), (3,2)]

theorem boundg40 : Universal (edge g40) 4 :=
  LeafCertificates.relabel g40 PortPilot.g12 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

def g39p1 : Rule (edge g39) :=
  labelled_rule g39 g34 g40 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg34) (by exact @boundg40) (by decide) (by decide)

def g41 : Edges 6 := [(1,0), (3,0), (4,3), (5,4)]

theorem boundg41 : Universal (edge g41) 6 :=
  combine_pieces g41 g32 g25 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg32) (by exact @boundg25) (by decide) (by decide)

def g39p2 : Rule (edge g39) :=
  labelled_rule g39 g25 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg25) (by exact @boundg41) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 9 :=
  by_window ([g39p1, g39p2] : List (Rule (edge g39))).get 9 1 4 (by decide) (by decide)

def g33p7 : Rule (edge g33) :=
  labelled_rule g33 g2 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 9 (by exact @boundg2) (by exact @boundg39) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 10 :=
  by_window ([g33p1, g33p2, g33p5, g33p6, g33p7] : List (Rule (edge g33))).get 10 0 5 (by decide) (by decide)

def g29p4 : Rule (edge g29) :=
  labelled_rule g29 g2 g33 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg2) (by exact @boundg33) (by decide) (by decide)

def g42 : Edges 4 := [(0,1), (2,0), (3,0)]

theorem boundg42 : Universal (edge g42) 5 :=
  LeafCertificates.relabel g42 PortPilot.g16 ([0, 3, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

def g29p1 : Rule (edge g29) :=
  labelled_rule g29 g42 g35 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 6 (by exact @boundg42) (by exact @boundg35) (by decide) (by decide)

def g43 : Edges 6 := [(1,0), (2,1), (2,3), (4,2), (5,2)]

theorem boundg43 : Universal (edge g43) 7 :=
  LeafCertificates.relabel g43 PortBatch.g116 ([5, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

def g29p6 : Rule (edge g29) :=
  labelled_rule g29 g26 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg26) (by exact @boundg43) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 12 :=
  by_window ([g29p2, g29p4, g29p1, g29p6] : List (Rule (edge g29))).get 12 0 6 (by decide) (by decide)

def g28p8 : Rule (edge g28) :=
  labelled_rule g28 g2 g29 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg2) (by exact @boundg29) (by decide) (by decide)

def g44 : Edges 6 := [(1,0), (2,1), (3,2), (4,2), (5,2)]

theorem boundg44 : Universal (edge g44) 8 :=
  LeafCertificates.relabel g44 PortBatch.g119 ([5, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

def g28p1 : Rule (edge g28) :=
  labelled_rule g28 g42 g44 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 8 (by exact @boundg42) (by exact @boundg44) (by decide) (by decide)

def g28p6 : Rule (edge g28) :=
  labelled_rule g28 g18 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 7 (by exact @boundg18) (by exact @boundg43) (by decide) (by decide)

def g45 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,0)]

def g45p2 : Rule (edge g45) :=
  labelled_rule g45 g9 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3)]).get
    2 4 (by exact @boundg9) (by exact @boundg38) (by decide) (by decide)

def g45p4 : Rule (edge g45) :=
  labelled_rule g45 g2 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg2) (by exact @boundg37) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 9 :=
  by_window ([g45p2, g45p4] : List (Rule (edge g45))).get 9 0 4 (by decide) (by decide)

def g28p7 : Rule (edge g28) :=
  labelled_rule g28 g6 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 9 (by exact @boundg6) (by exact @boundg45) (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 14 :=
  by_window ([g28p2, g28p8, g28p1, g28p6, g28p7] : List (Rule (edge g28))).get 14 0 7 (by decide) (by decide)

def g22p4 : Rule (edge g22) :=
  labelled_rule g22 g2 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg2) (by exact @boundg28) (by decide) (by decide)

def g46 : Edges 5 := [(0,1), (2,0), (3,0), (4,0)]

theorem boundg46 : Universal (edge g46) 7 :=
  LeafCertificates.relabel g46 g17 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg17) (by decide)

def g22p1 : Rule (edge g22) :=
  labelled_rule g22 g46 g44 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    7 8 (by exact @boundg46) (by exact @boundg44) (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 17 :=
  by_window ([g22p2, g22p4, g22p1] : List (Rule (edge g22))).get 17 0 8 (by decide) (by decide)

def g12p8 : Rule (edge g12) :=
  labelled_rule g12 g22 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @boundg22) (by exact @boundg6) (by decide) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 7 0 3) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inl false, .inl true, .inr ⟨(true,true),(0 : Fin 3)⟩, .inr ⟨(true,true),(1 : Fin 3)⟩, .inr ⟨(true,true),(2 : Fin 3)⟩, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g12) :=
  PortOrder.labelled g12 (PortOrder.four 4 7 0 3) (PortOrder.four 6 9 0 3) (PortOrder.four 6 13 0 14)
    (PortOrder.forests g18 g21 g2 g6) (PortOrder.four_bounds g18 g21 g2 g6 (by exact @boundg18) (by exact @boundg21) (by exact @boundg2) (by exact @boundg6))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g12.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g18 g21 g2 g6) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case50 : Universal (edge g12) 30 :=
  SingleCatalog.equal_score ([g12p0, g12p7, g12p8] : List (Rule (edge g12))).get a2 15 true (by decide) (by decide) (by decide)

noncomputable def a3roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 0 11) p)) :=
  ([.inr ⟨(true,true),(0 : Fin 11)⟩, .inr ⟨(true,true),(1 : Fin 11)⟩, .inr ⟨(true,true),(2 : Fin 11)⟩, .inr ⟨(true,true),(3 : Fin 11)⟩, .inr ⟨(true,true),(4 : Fin 11)⟩, .inr ⟨(true,true),(5 : Fin 11)⟩, .inr ⟨(true,true),(6 : Fin 11)⟩, .inl true, .inr ⟨(true,true),(7 : Fin 11)⟩, .inr ⟨(true,true),(8 : Fin 11)⟩, .inr ⟨(true,true),(9 : Fin 11)⟩, .inr ⟨(true,true),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g12) :=
  PortOrder.labelled g12 (PortOrder.four 3 0 0 11) (PortOrder.four 3 0 0 13) (PortOrder.four 14 0 0 13)
    (PortOrder.forests g6 g2 g2 g20) (PortOrder.four_bounds g6 g2 g2 g20 (by exact @boundg6) (by exact @boundg2) (by exact @boundg2) (by exact @boundg20))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g12.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g2 g20) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (true,true), (false,false)] (by decide) (by decide) (by decide) (by decide)

theorem case51 : Universal (edge g12) 30 :=
  SingleCatalog.equal_score ([g12p0, g12p7, g12p8] : List (Rule (edge g12))).get a3 15 true (by decide) (by decide) (by decide)

def g47 : Edges 16 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (13,12), (14,12), (15,12)]

def g48 : Edges 15 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (11,7), (12,11), (13,11), (14,11)]

theorem boundg48 : Universal (edge g48) 17 :=
  combine_pieces g48 g22 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @boundg22) (by exact @boundg6) (by decide) (by decide)

def g47p8 : Rule (edge g47) :=
  labelled_rule g47 g48 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg48) (by exact @boundg2) (by decide) (by decide)

def g49 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (8,7), (9,7), (10,7)]

theorem boundg49 : Universal (edge g49) 13 :=
  combine_pieces g49 g21 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg21) (by exact @boundg18) (by decide) (by decide)

def g47p7 : Rule (edge g47) :=
  labelled_rule g47 g18 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg18) (by exact @boundg49) (by decide) (by decide)

noncomputable def a4roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 0 11) p)) :=
  ([.inr ⟨(true,true),(0 : Fin 11)⟩, .inr ⟨(true,true),(1 : Fin 11)⟩, .inr ⟨(true,true),(2 : Fin 11)⟩, .inr ⟨(true,true),(3 : Fin 11)⟩, .inr ⟨(true,true),(4 : Fin 11)⟩, .inr ⟨(true,true),(5 : Fin 11)⟩, .inr ⟨(true,true),(6 : Fin 11)⟩, .inl true, .inr ⟨(true,true),(7 : Fin 11)⟩, .inr ⟨(true,true),(8 : Fin 11)⟩, .inr ⟨(true,true),(9 : Fin 11)⟩, .inr ⟨(true,true),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g47) :=
  PortOrder.labelled g47 (PortOrder.four 3 0 0 11) (PortOrder.four 3 0 0 13) (PortOrder.four 14 0 0 13)
    (PortOrder.forests g6 g2 g2 g49) (PortOrder.four_bounds g6 g2 g2 g49 (by exact @boundg6) (by exact @boundg2) (by exact @boundg2) (by exact @boundg49))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g47.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g2 g49) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (true,true), (false,false)] (by decide) (by decide) (by decide) (by decide)

theorem case52 : Universal (edge g47) 30 :=
  SingleCatalog.equal_score ([g47p8, g47p7] : List (Rule (edge g47))).get a4 15 true (by decide) (by decide) (by decide)

def g50 : Edges 16 := [(1,0), (1,4), (2,1), (3,2), (5,1), (6,1), (7,1), (8,1), (9,0), (10,9), (10,11), (12,9), (13,9), (14,9), (15,9)]

def g51 : Edges 6 := [(1,0)]

def g52 : Edges 9 := [(2,0), (3,2), (3,4), (5,2), (6,2), (7,2), (8,2)]

theorem boundg51 : Universal (edge g51) 6 :=
  LeafCertificates.relabel g51 PortBatch.g508 ([0, 5, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg508) (by decide)

def g53 : Edges 8 := [(1,0), (2,1), (2,3), (4,1), (5,1), (6,1), (7,1)]

def g54 : Edges 6 := [(0,1)]

theorem boundg54 : Universal (edge g54) 6 :=
  LeafCertificates.relabel g54 g51 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg51) (by decide)

def g53p1 : Rule (edge g53) :=
  labelled_rule g53 g54 g25 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg54) (by exact @boundg25) (by decide) (by decide)

def g55 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1)]

theorem boundg55 : Universal (edge g55) 11 :=
  LeafCertificates.relabel g55 PendantCases.g669 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg669) (by decide)

def g53p3 : Rule (edge g53) :=
  labelled_rule g53 g55 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 0 (by exact @boundg55) (by exact @boundg2) (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 12 :=
  by_window ([g53p1, g53p3] : List (Rule (edge g53))).get 12 6 0 (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 12 :=
  combine_pieces g52 g53 g25 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 1 (by exact @boundg53) (by exact @boundg25) (by decide) (by decide)

def g50p1 : Rule (edge g50) :=
  labelled_rule g50 g51 g52 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    6 12 (by exact @boundg51) (by exact @boundg52) (by decide) (by decide)

def g56 : Edges 14 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,0), (8,7), (8,9), (10,7), (11,7), (12,7), (13,7)]

def g57 : Edges 4 := []

theorem boundg57 : Universal (edge g57) 4 :=
  LeafCertificates.relabel g57 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

def g56p1 : Rule (edge g56) :=
  labelled_rule g56 g57 g52 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 12 (by exact @boundg57) (by exact @boundg52) (by decide) (by decide)

def g58 : Edges 13 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,0), (7,6), (7,8), (9,6), (10,6), (11,6), (12,6)]

def g58p1 : Rule (edge g58) :=
  labelled_rule g58 g6 g52 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @boundg6) (by exact @boundg52) (by decide) (by decide)

def g58p6 : Rule (edge g58) :=
  labelled_rule g58 g54 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 9 (by exact @boundg54) (by exact @boundg15) (by decide) (by decide)

def g59 : Edges 12 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,0), (8,6), (9,6), (10,6), (11,6)]

def g60 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,0), (7,6), (8,6), (9,6), (10,6)]

theorem boundg60 : Universal (edge g60) 17 :=
  LeafCertificates.relabel g60 PendantCases.g130 ([0, 1, 5, 2, 3, 4, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PendantCases.boundg130) (by decide)

theorem boundg59 : Universal (edge g59) 17 :=
  combine_pieces g59 g60 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 1 (by exact @boundg60) (by exact @boundg25) (by decide) (by decide)

def g58p7 : Rule (edge g58) :=
  labelled_rule g58 g2 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg2) (by exact @boundg59) (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 20 :=
  by_window ([g58p1, g58p6, g58p7] : List (Rule (edge g58))).get 20 0 9 (by decide) (by decide)

def g56p3 : Rule (edge g56) :=
  labelled_rule g56 g2 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg2) (by exact @boundg58) (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 24 :=
  by_window ([g56p1, g56p3] : List (Rule (edge g56))).get 24 0 12 (by decide) (by decide)

def g50p2 : Rule (edge g50) :=
  labelled_rule g50 g25 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 24 (by exact @boundg25) (by exact @boundg56) (by decide) (by decide)

def g61 : Edges 15 := [(1,0), (1,4), (2,1), (3,2), (5,1), (6,1), (7,1), (8,1), (9,0), (11,9), (12,9), (13,9), (14,9)]

def g62 : Edges 14 := [(1,0), (1,4), (2,1), (3,2), (5,1), (6,1), (7,1), (8,1), (9,0), (10,9), (11,9), (12,9), (13,9)]

def g63 : Edges 7 := [(2,0), (3,2), (4,2), (5,2), (6,2)]

theorem boundg63 : Universal (edge g63) 9 :=
  LeafCertificates.relabel g63 PortBatch.g504 ([2, 6, 1, 0, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg504) (by decide)

def g62p1 : Rule (edge g62) :=
  labelled_rule g62 g51 g63 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 9 (by exact @boundg51) (by exact @boundg63) (by decide) (by decide)

def g64 : Edges 9 := [(1,0), (1,4), (2,1), (3,2), (5,1), (6,1), (7,1), (8,1)]

def g64p1 : Rule (edge g64) :=
  labelled_rule g64 g51 g9 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 2 (by exact @boundg51) (by exact @boundg9) (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 15 :=
  by_window ([g64p1] : List (Rule (edge g64))).get 15 6 2 (by decide) (by decide)

def g62p9 : Rule (edge g62) :=
  labelled_rule g62 g57 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 15 (by exact @boundg57) (by exact @boundg64) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 25 :=
  by_window ([g62p1, g62p9] : List (Rule (edge g62))).get 25 4 9 (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 25 :=
  combine_pieces g61 g62 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inl 10, .inl 11, .inl 12, .inl 13]).get
    25 1 (by exact @boundg62) (by exact @boundg25) (by decide) (by decide)

def g50p10 : Rule (edge g50) :=
  labelled_rule g50 g2 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 25 (by exact @boundg2) (by exact @boundg61) (by decide) (by decide)

noncomputable def a5roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 0 4 9) p)) :=
  ([.inr ⟨(true,true),(0 : Fin 9)⟩, .inl true, .inl false, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(true,true),(1 : Fin 9)⟩, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(true,true),(2 : Fin 9)⟩, .inr ⟨(true,true),(3 : Fin 9)⟩, .inr ⟨(true,true),(4 : Fin 9)⟩, .inr ⟨(true,true),(5 : Fin 9)⟩, .inr ⟨(true,true),(6 : Fin 9)⟩, .inr ⟨(true,true),(7 : Fin 9)⟩, .inr ⟨(true,true),(8 : Fin 9)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g50) :=
  PortOrder.labelled g50 (PortOrder.four 1 0 4 9) (PortOrder.four 1 0 4 12) (PortOrder.four 14 0 13 12)
    (PortOrder.forests g25 g2 g57 g52) (PortOrder.four_bounds g25 g2 g57 g52 (by exact @boundg25) (by exact @boundg2) (by exact @boundg57) (by exact @boundg52))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g50.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g25 g2 g57 g52) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,true), (true,true), (true,false), (false,false)] (by decide) (by decide) (by decide) (by decide)

theorem case53 : Universal (edge g50) 30 :=
  SingleCatalog.equal_score ([g50p1, g50p2, g50p10] : List (Rule (edge g50))).get a5 15 false (by decide) (by decide) (by decide)

def g65 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (9,10), (9,11), (9,12), (13,0), (14,13), (15,13)]

def g66 : Edges 15 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (13,12), (14,12)]

def g67 : Edges 11 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (9,8), (10,8)]

theorem boundg67 : Universal (edge g67) 12 :=
  LeafCertificates.relabel g67 g7 ([1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @boundg7) (by decide)

theorem boundg66 : Universal (edge g66) 16 :=
  combine_pieces g66 g19 g67 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg19) (by exact @boundg67) (by decide) (by decide)

def g65p0 : Rule (edge g65) :=
  labelled_rule g65 g66 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg66) (by exact @boundg2) (by decide) (by decide)

def g68 : Edges 12 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11)]

def g69 : Edges 8 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7)]

theorem boundg69 : Universal (edge g69) 10 :=
  LeafCertificates.relabel g69 PortBatch.g541 ([1, 0, 2, 3, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg541) (by decide)

theorem boundg68 : Universal (edge g68) 14 :=
  combine_pieces g68 g19 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 10 (by exact @boundg19) (by exact @boundg69) (by decide) (by decide)

noncomputable def a6roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g65) :=
  PortOrder.labelled g65 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g9 g2 g68 g2) (PortOrder.four_bounds g9 g2 g68 g2 (by exact @boundg9) (by exact @boundg2) (by exact @boundg68) (by exact @boundg2))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g65.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g2 g68 g2) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case54 : Universal (edge g65) 30 :=
  SingleCatalog.equal_score ([g65p0] : List (Rule (edge g65))).get a6 15 true (by decide) (by decide) (by decide)

def g70 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (10,9), (11,9), (12,9), (13,0), (13,14), (13,15)]

def g71 : Edges 15 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8), (12,13), (12,14)]

def g72 : Edges 11 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,9), (8,10)]

theorem boundg72 : Universal (edge g72) 12 :=
  LeafCertificates.relabel g72 g4 ([4, 5, 6, 7, 1, 0, 2, 3, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg4) (by decide)

theorem boundg71 : Universal (edge g71) 16 :=
  combine_pieces g71 g19 g72 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg19) (by exact @boundg72) (by decide) (by decide)

def g70p0 : Rule (edge g70) :=
  labelled_rule g70 g71 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg71) (by exact @boundg2) (by decide) (by decide)

def g73 : Edges 11 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (8,9), (8,10)]

def g74 : Edges 7 := [(0,1), (0,2), (0,3), (4,5), (4,6)]

theorem boundg74 : Universal (edge g74) 8 :=
  LeafCertificates.relabel g74 g5 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg5) (by decide)

theorem boundg73 : Universal (edge g73) 12 :=
  combine_pieces g73 g19 g74 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg19) (by exact @boundg74) (by decide) (by decide)

noncomputable def a7roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g70) :=
  PortOrder.labelled g70 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g73 g2) (PortOrder.four_bounds g6 g2 g73 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg73) (by exact @boundg2))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g70.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g73 g2) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case55 : Universal (edge g70) 30 :=
  SingleCatalog.equal_score ([g70p0] : List (Rule (edge g70))).get a7 15 true (by decide) (by decide) (by decide)

def g75 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (10,9), (11,9), (12,9), (13,0), (14,13), (15,13)]

def g76 : Edges 15 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8), (13,12), (14,12)]

theorem boundg76 : Universal (edge g76) 16 :=
  LeafCertificates.relabel g76 g1 ([1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg1) (by decide)

def g75p0 : Rule (edge g75) :=
  labelled_rule g75 g76 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg76) (by exact @boundg2) (by decide) (by decide)

noncomputable def a8roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g75) :=
  PortOrder.labelled g75 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g67 g2) (PortOrder.four_bounds g6 g2 g67 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg67) (by exact @boundg2))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g75.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g67 g2) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case56 : Universal (edge g75) 30 :=
  SingleCatalog.equal_score ([g75p0] : List (Rule (edge g75))).get a8 15 true (by decide) (by decide) (by decide)

def g77 : Edges 12 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8)]

theorem boundg77 : Universal (edge g77) 14 :=
  LeafCertificates.relabel g77 g10 ([1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg10) (by decide)

noncomputable def a9roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g75) :=
  PortOrder.labelled g75 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g9 g2 g77 g2) (PortOrder.four_bounds g9 g2 g77 g2 (by exact @boundg9) (by exact @boundg2) (by exact @boundg77) (by exact @boundg2))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g75.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g2 g77 g2) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case57 : Universal (edge g75) 30 :=
  SingleCatalog.equal_score ([g75p0] : List (Rule (edge g75))).get a9 15 true (by decide) (by decide) (by decide)

def g78 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,9), (13,0), (13,14), (13,15)]

def g79 : Edges 15 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (9,8), (10,8), (11,8), (12,13), (12,14)]

theorem boundg79 : Universal (edge g79) 16 :=
  LeafCertificates.relabel g79 g76 ([8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg76) (by decide)

def g78p0 : Rule (edge g78) :=
  labelled_rule g78 g79 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg79) (by exact @boundg2) (by decide) (by decide)

noncomputable def a10roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g78) :=
  PortOrder.labelled g78 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g72 g2) (PortOrder.four_bounds g6 g2 g72 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg72) (by exact @boundg2))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g78.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g72 g2) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case58 : Universal (edge g78) 30 :=
  SingleCatalog.equal_score ([g78p0] : List (Rule (edge g78))).get a10 15 true (by decide) (by decide) (by decide)

noncomputable def a11roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g78) :=
  PortOrder.labelled g78 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g72 g2) (PortOrder.four_bounds g6 g2 g72 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg72) (by exact @boundg2))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g78.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g72 g2) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case59 : Universal (edge g78) 30 :=
  SingleCatalog.equal_score ([g78p0] : List (Rule (edge g78))).get a11 15 true (by decide) (by decide) (by decide)

def g80 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,9), (13,0), (14,13), (15,13)]

def g81 : Edges 15 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (9,8), (10,8), (11,8), (13,12), (14,12)]

theorem boundg81 : Universal (edge g81) 16 :=
  LeafCertificates.relabel g81 g71 ([8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg71) (by decide)

def g80p0 : Rule (edge g80) :=
  labelled_rule g80 g81 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg81) (by exact @boundg2) (by decide) (by decide)

def g82 : Edges 11 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (9,8), (10,8)]

theorem boundg82 : Universal (edge g82) 12 :=
  LeafCertificates.relabel g82 g72 ([4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg72) (by decide)

noncomputable def a12roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g80) :=
  PortOrder.labelled g80 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g82 g2) (PortOrder.four_bounds g6 g2 g82 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg82) (by exact @boundg2))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g80.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g82 g2) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case60 : Universal (edge g80) 30 :=
  SingleCatalog.equal_score ([g80p0] : List (Rule (edge g80))).get a12 15 true (by decide) (by decide) (by decide)

noncomputable def a13roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g80) :=
  PortOrder.labelled g80 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g82 g2) (PortOrder.four_bounds g6 g2 g82 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg82) (by exact @boundg2))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g80.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g82 g2) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case61 : Universal (edge g80) 30 :=
  SingleCatalog.equal_score ([g80p0] : List (Rule (edge g80))).get a13 15 true (by decide) (by decide) (by decide)

def g83 : Edges 12 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (9,8), (10,8), (11,8)]

theorem boundg83 : Universal (edge g83) 14 :=
  LeafCertificates.relabel g83 g77 ([8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg77) (by decide)

noncomputable def a14roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a14 : PortOrder.Rule (edge g80) :=
  PortOrder.labelled g80 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g9 g2 g83 g2) (PortOrder.four_bounds g9 g2 g83 g2 (by exact @boundg9) (by exact @boundg2) (by exact @boundg83) (by exact @boundg2))
    a14roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g80.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g2 g83 g2) p)) (a14roles e.1) (a14roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case62 : Universal (edge g80) 30 :=
  SingleCatalog.equal_score ([g80p0] : List (Rule (edge g80))).get a14 15 true (by decide) (by decide) (by decide)

def g84 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,9), (13,0), (13,14), (13,15)]

def g85 : Edges 15 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (9,8), (10,8), (11,8), (12,13), (12,14)]

theorem boundg85 : Universal (edge g85) 16 :=
  LeafCertificates.relabel g85 g66 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg66) (by decide)

def g84p0 : Rule (edge g84) :=
  labelled_rule g84 g85 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg85) (by exact @boundg2) (by decide) (by decide)

def g86 : Edges 11 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (8,10)]

theorem boundg86 : Universal (edge g86) 12 :=
  LeafCertificates.relabel g86 g67 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg67) (by decide)

noncomputable def a15roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a15 : PortOrder.Rule (edge g84) :=
  PortOrder.labelled g84 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g86 g2) (PortOrder.four_bounds g6 g2 g86 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg86) (by exact @boundg2))
    a15roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g84.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g86 g2) p)) (a15roles e.1) (a15roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case63 : Universal (edge g84) 30 :=
  SingleCatalog.equal_score ([g84p0] : List (Rule (edge g84))).get a15 15 true (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.RootedPairs03
