import Sumner_ForkSavingsLabels
import Sumner_RootSlackLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkSavingsGroup3
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (13,12), (14,12), (15,12)]

def g1 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (11,10)]

def g2 : Edges 0 := []

def g3 : Edges 2 := [(1,0)]

def g4 : Edges 8 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5)]

theorem boundg2 : Universal (edge g2) 0 :=
  LeafCertificates.relabel g2 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

theorem boundg3 : Universal (edge g3) 2 :=
  LeafCertificates.relabel g3 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

theorem boundg4 : Universal (edge g4) 10 :=
  LeafCertificates.relabel g4 PortBatch.g541 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg541) (by decide)

noncomputable def a0roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 8 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g1) :=
  PortOrder.labelled g1 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g2 g3 g4 g2) (PortOrder.four_bounds g2 g3 g4 g2 (by exact @boundg2) (by exact @boundg3) (by exact @boundg4) (by exact @boundg2))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g3 g4 g2) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1))).get ([a0] : List (PortOrder.Rule (edge g1))).get 22 11 (by decide) (by decide) (by decide)

def g5 : Edges 11 := [(2,1), (3,1), (4,0), (4,5), (6,5), (7,5), (8,0), (8,9), (10,9)]

def g6 : Edges 8 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6)]

def g7 : Edges 3 := [(1,0), (2,0)]

def g8 : Edges 7 := [(2,1), (3,1), (4,0), (4,5), (6,5)]

def g9 : Edges 4 := [(1,0), (1,2), (3,2)]

theorem boundg7 : Universal (edge g7) 4 :=
  LeafCertificates.relabel g7 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg9 : Universal (edge g9) 4 :=
  LeafCertificates.relabel g9 PortBatch.g8 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem boundg8 : Universal (edge g8) 7 :=
  combine_pieces g8 g7 g9 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3]).get
    4 4 (by exact @boundg7) (by exact @boundg9) (by decide) (by decide)

def g6p1 : Rule (edge g6) :=
  labelled_rule g6 g2 g8 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg2) (by exact @boundg8) (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 14 :=
  by_window ([g6p1] : List (Rule (edge g6))).get 14 0 7 (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 14 :=
  combine_pieces g5 g6 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 4 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def site054Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site054Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site054 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-133620802" g0 12 true site054Leaves g1 0 1 site054Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=14) (by exact @boundg1)
    (RootSlack.without_certificate g1 1 g5 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg5))

def g10 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (13,12), (14,12), (15,12)]

def g11 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (10,11)]

def g12 : Edges 7 := [(0,1), (2,1), (3,1), (5,4), (5,6)]

theorem boundg12 : Universal (edge g12) 8 :=
  LeafCertificates.relabel g12 PortBatch.g652 ([0, 1, 2, 3, 5, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

noncomputable def a1roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 7 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g11) :=
  PortOrder.labelled g11 (PortOrder.four 0 3 7 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 11 8 0)
    (PortOrder.forests g2 g7 g12 g2) (PortOrder.four_bounds g2 g7 g12 g2 (by exact @boundg2) (by exact @boundg7) (by exact @boundg12) (by exact @boundg2))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g11.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g7 g12 g2) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g13 : Edges 2 := [(0,1)]

theorem boundg13 : Universal (edge g13) 2 :=
  LeafCertificates.relabel g13 g3 ([1, 0]).get false (by decide) (by decide) (by exact @boundg3) (by decide)

noncomputable def a2roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 8 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g11) :=
  PortOrder.labelled g11 (PortOrder.four 2 0 8 0) (PortOrder.four 2 0 10 0) (PortOrder.four 10 0 10 0)
    (PortOrder.forests g13 g2 g4 g2) (PortOrder.four_bounds g13 g2 g4 g2 (by exact @boundg13) (by exact @boundg2) (by exact @boundg4) (by exact @boundg2))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g11.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g13 g2 g4 g2) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g11))).get ([a1, a2] : List (PortOrder.Rule (edge g11))).get 22 11 (by decide) (by decide) (by decide)

def g14 : Edges 11 := [(2,1), (3,1), (4,0), (4,5), (6,5), (7,5), (8,0), (9,8), (9,10)]

def g15 : Edges 8 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7)]

def g16 : Edges 7 := [(2,1), (3,1), (4,0), (5,4), (5,6)]

def g17 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg17 : Universal (edge g17) 4 :=
  LeafCertificates.relabel g17 PortPilot.g29 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

theorem boundg16 : Universal (edge g16) 7 :=
  combine_pieces g16 g7 g17 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3]).get
    4 4 (by exact @boundg7) (by exact @boundg17) (by decide) (by decide)

def g15p1 : Rule (edge g15) :=
  labelled_rule g15 g2 g16 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg2) (by exact @boundg16) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 14 :=
  by_window ([g15p1] : List (Rule (edge g15))).get 14 0 7 (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 14 :=
  combine_pieces g14 g15 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 4 (by exact @boundg15) (by exact @boundg7) (by decide) (by decide)

def site055Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site055Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site055 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-133620806" g10 12 true site055Leaves g11 0 1 site055Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=14) (by exact @boundg11)
    (RootSlack.without_certificate g11 1 g14 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg14))

def g18 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (13,12), (14,12), (15,12)]

def g19 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10)]

def g20 : Edges 8 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7)]

def g21 : Edges 4 := [(0,1), (2,1), (3,1)]

def g22 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg21 : Universal (edge g21) 6 :=
  LeafCertificates.relabel g21 PortPilot.g40 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg22 : Universal (edge g22) 6 :=
  LeafCertificates.relabel g22 g21 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg21) (by decide)

theorem boundg20 : Universal (edge g20) 10 :=
  combine_pieces g20 g21 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3]).get
    6 6 (by exact @boundg21) (by exact @boundg22) (by decide) (by decide)

noncomputable def a3roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 8 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g19) :=
  PortOrder.labelled g19 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g2 g3 g20 g2) (PortOrder.four_bounds g2 g3 g20 g2 (by exact @boundg2) (by exact @boundg3) (by exact @boundg20) (by exact @boundg2))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g19.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g3 g20 g2) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g19))).get ([a3] : List (PortOrder.Rule (edge g19))).get 22 11 (by decide) (by decide) (by decide)

def g23 : Edges 11 := [(2,1), (3,1), (4,0), (5,4), (5,6), (5,7), (8,0), (8,9), (10,9)]

def g24 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6)]

def g25 : Edges 7 := [(1,0), (2,1), (2,3), (2,4), (6,5)]

theorem boundg25 : Universal (edge g25) 7 :=
  LeafCertificates.relabel g25 PortPilot.g86 ([4, 0, 1, 2, 3, 6, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg86) (by decide)

def g24p5 : Rule (edge g24) :=
  labelled_rule g24 g2 g25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg2) (by exact @boundg25) (by decide) (by decide)

def g26 : Edges 3 := [(0,1), (0,2)]

theorem boundg26 : Universal (edge g26) 4 :=
  LeafCertificates.relabel g26 g7 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg7) (by decide)

def g24p1 : Rule (edge g24) :=
  labelled_rule g24 g26 g9 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg26) (by exact @boundg9) (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 11 :=
  by_window ([g24p5, g24p1] : List (Rule (edge g24))).get 11 0 4 (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 12 :=
  combine_pieces g23 g24 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg24) (by exact @boundg7) (by decide) (by decide)

def site056Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site056Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site056 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-133620818" g18 12 true site056Leaves g19 0 1 site056Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=12) (by exact @boundg19)
    (RootSlack.without_certificate g19 1 g23 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg23))

def g27 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (13,12), (14,12), (15,12)]

def g28 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11)]

def g29 : Edges 11 := [(2,1), (3,1), (4,0), (5,4), (5,6), (5,7), (8,0), (9,8), (9,10)]

def g30 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7)]

def g31 : Edges 7 := [(1,0), (4,0), (5,4), (5,6)]

def g32 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

def g33 : Edges 2 := []

theorem boundg32 : Universal (edge g32) 5 :=
  PortSmall.certified g32 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 2, 4]).get, ([2, 1, 4, 3, 0]).get, ([2, 4, 1, 0, 3]).get, ([1, 0, 4, 2, 3]).get, ([3, 0, 2, 1, 4]).get, ([0, 2, 3, 1, 4]).get, ([2, 1, 0, 3, 4]).get] (by decide) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 2 :=
  LeafCertificates.relabel g33 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg31 : Universal (edge g31) 7 :=
  combine_pieces g31 g32 g33 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg32) (by exact @boundg33) (by decide) (by decide)

def g30p2 : Rule (edge g30) :=
  labelled_rule g30 g2 g31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg2) (by exact @boundg31) (by decide) (by decide)

def g30p1 : Rule (edge g30) :=
  labelled_rule g30 g26 g17 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg26) (by exact @boundg17) (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 11 :=
  by_window ([g30p2, g30p1] : List (Rule (edge g30))).get 11 0 4 (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 12 :=
  combine_pieces g29 g30 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg30) (by exact @boundg7) (by decide) (by decide)

def g28p1 : Rule (edge g28) :=
  labelled_rule g28 g2 g29 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg2) (by exact @boundg29) (by decide) (by decide)

noncomputable def a4roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 8 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g28) :=
  PortOrder.labelled g28 (PortOrder.four 2 0 8 0) (PortOrder.four 2 0 10 0) (PortOrder.four 10 0 10 0)
    (PortOrder.forests g13 g2 g20 g2) (PortOrder.four_bounds g13 g2 g20 g2 (by exact @boundg13) (by exact @boundg2) (by exact @boundg20) (by exact @boundg2))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g28.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g13 g2 g20 g2) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 22 :=
  PortOrder.by_crossing ([g28p1] : List (Rule (edge g28))).get ([a4] : List (PortOrder.Rule (edge g28))).get 22 11 (by decide) (by decide) (by decide)

def site057Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site057Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site057 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-133620822" g27 12 true site057Leaves g28 0 1 site057Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=12) (by exact @boundg28)
    (RootSlack.without_certificate g28 1 g29 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg29))

def g34 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (13,12), (14,12), (15,12)]

def g35 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10)]

def g36 : Edges 11 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (10,9)]

def g37 : Edges 9 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8)]

def g38 : Edges 8 := [(1,0), (4,0), (5,4), (5,6), (5,7)]

def g39 : Edges 6 := [(1,0), (2,0), (3,2), (3,4), (3,5)]

def g39p4 : Rule (edge g39) :=
  labelled_rule g39 g32 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg32) (by exact @boundg2) (by decide) (by decide)

def g39p2 : Rule (edge g39) :=
  labelled_rule g39 g26 g3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 2 (by exact @boundg26) (by exact @boundg3) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 8 :=
  by_window ([g39p4, g39p2] : List (Rule (edge g39))).get 8 4 0 (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 8 :=
  combine_pieces g38 g39 g33 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg39) (by exact @boundg33) (by decide) (by decide)

def g37p2 : Rule (edge g37) :=
  labelled_rule g37 g2 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg2) (by exact @boundg38) (by decide) (by decide)

def g40 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg40 : Universal (edge g40) 7 :=
  LeafCertificates.relabel g40 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def g37p1 : Rule (edge g37) :=
  labelled_rule g37 g26 g40 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 7 (by exact @boundg26) (by exact @boundg40) (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 14 :=
  by_window ([g37p2, g37p1] : List (Rule (edge g37))).get 14 0 7 (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 14 :=
  combine_pieces g36 g37 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    14 2 (by exact @boundg37) (by exact @boundg3) (by decide) (by decide)

def g35p9 : Rule (edge g35) :=
  labelled_rule g35 g2 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg2) (by exact @boundg36) (by decide) (by decide)

def g35p1 : Rule (edge g35) :=
  labelled_rule g35 g26 g24 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 11 (by exact @boundg26) (by exact @boundg24) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 22 :=
  by_window ([g35p9, g35p1] : List (Rule (edge g35))).get 22 0 11 (by decide) (by decide)

def site058Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site058Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site058 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-133620866" g34 12 true site058Leaves g35 0 9 site058Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=14) (by exact @boundg35)
    (RootSlack.without_certificate g35 9 g36 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 9, 10]).get
      (by decide) (by decide) (by exact @boundg36))

def g41 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (13,12), (14,12), (15,12)]

def g42 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11)]

def g43 : Edges 11 := [(1,0), (4,0), (5,4), (5,6), (5,7), (8,0), (9,8), (9,10)]

def g44 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8)]

def g45 : Edges 8 := [(1,0), (2,0), (5,0), (6,5), (6,7)]

theorem boundg45 : Universal (edge g45) 8 :=
  LeafCertificates.relabel g45 g38 ([5, 6, 7, 2, 3, 4, 0, 1]).get true (by decide) (by decide) (by exact @boundg38) (by decide)

def g44p3 : Rule (edge g44) :=
  labelled_rule g44 g2 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg2) (by exact @boundg45) (by decide) (by decide)

def g44p2 : Rule (edge g44) :=
  labelled_rule g44 g26 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @boundg26) (by exact @boundg32) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 12 :=
  by_window ([g44p3, g44p2] : List (Rule (edge g44))).get 12 0 5 (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 12 :=
  combine_pieces g43 g44 g33 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg44) (by exact @boundg33) (by decide) (by decide)

def g42p2 : Rule (edge g42) :=
  labelled_rule g42 g2 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg2) (by exact @boundg43) (by decide) (by decide)

def g42p1 : Rule (edge g42) :=
  labelled_rule g42 g26 g30 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 11 (by exact @boundg26) (by exact @boundg30) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 22 :=
  by_window ([g42p2, g42p1] : List (Rule (edge g42))).get 22 0 11 (by decide) (by decide)

def site059Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site059Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site059 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-133620870" g41 12 true site059Leaves g42 0 2 site059Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=12) (by exact @boundg42)
    (RootSlack.without_certificate g42 2 g43 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg43))

def g46 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (11,9), (12,9), (13,0), (13,14), (13,15)]

def g47 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (9,10), (9,11)]

noncomputable def a5roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 8 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g47) :=
  PortOrder.labelled g47 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g2 g33 g4 g2) (PortOrder.four_bounds g2 g33 g4 g2 (by exact @boundg2) (by exact @boundg33) (by exact @boundg4) (by exact @boundg2))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g47.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g33 g4 g2) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g47))).get ([a5] : List (PortOrder.Rule (edge g47))).get 22 11 (by decide) (by decide) (by decide)

def g48 : Edges 11 := [(2,1), (3,1), (4,0), (4,5), (6,5), (7,5), (8,0), (8,9), (8,10)]

def g49 : Edges 8 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (5,7)]

theorem boundg49 : Universal (edge g49) 14 :=
  LeafCertificates.relabel g49 PortBatch.g654 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg654) (by decide)

theorem boundg48 : Universal (edge g48) 14 :=
  combine_pieces g48 g49 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 4 (by exact @boundg49) (by exact @boundg7) (by decide) (by decide)

def site060Leaves : Fin 3 ↪ Fin 16 := ⟨([10, 11, 12]).get,by decide⟩
def site060Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site060 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-133639096" g46 9 true site060Leaves g47 0 1 site060Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=14) (by exact @boundg47)
    (RootSlack.without_certificate g47 1 g48 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg48))

def g50 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (11,9), (12,9), (13,0), (14,13), (15,13)]

def g51 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,0), (10,9), (11,9)]

def g52 : Edges 7 := [(0,1), (2,1), (3,1), (5,4), (6,4)]

theorem boundg52 : Universal (edge g52) 8 :=
  LeafCertificates.relabel g52 PortBatch.g655 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

noncomputable def a6roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 7 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g51) :=
  PortOrder.labelled g51 (PortOrder.four 0 3 7 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 11 8 0)
    (PortOrder.forests g2 g7 g52 g2) (PortOrder.four_bounds g2 g7 g52 g2 (by exact @boundg2) (by exact @boundg7) (by exact @boundg52) (by exact @boundg2))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g51.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g7 g52 g2) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a7roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 8 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g51) :=
  PortOrder.labelled g51 (PortOrder.four 2 0 8 0) (PortOrder.four 2 0 10 0) (PortOrder.four 10 0 10 0)
    (PortOrder.forests g33 g2 g4 g2) (PortOrder.four_bounds g33 g2 g4 g2 (by exact @boundg33) (by exact @boundg2) (by exact @boundg4) (by exact @boundg2))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g51.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g33 g2 g4 g2) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g51))).get ([a6, a7] : List (PortOrder.Rule (edge g51))).get 22 11 (by decide) (by decide) (by decide)

def g53 : Edges 11 := [(2,1), (3,1), (4,0), (4,5), (6,5), (7,5), (8,0), (9,8), (10,8)]

def g54 : Edges 8 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (7,5)]

def g55 : Edges 8 := [(0,1), (0,5), (2,1), (2,3), (2,4), (5,6), (5,7)]

def g56 : Edges 1 := []

theorem boundg56 : Universal (edge g56) 1 :=
  LeafCertificates.relabel g56 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 8 → ℕ := ([0, 0, 0, 0, 0, 6, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g55) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g55) middle0grade 13 5 6 {5}
    [(0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (6,5,true,0), (7,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g55) (edge g56) middle0grade {5} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg56) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g57 : Edges 7 := [(1,0), (4,0), (5,4), (6,4)]

def g58 : Edges 5 := [(1,0), (2,0), (3,2), (4,2)]

theorem boundg58 : Universal (edge g58) 5 :=
  LeafCertificates.relabel g58 PortBatch.g358 ([1, 2, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

theorem boundg57 : Universal (edge g57) 7 :=
  combine_pieces g57 g58 g33 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg58) (by exact @boundg33) (by decide) (by decide)

def g54p2 : Rule (edge g54) :=
  labelled_rule g54 g57 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg57) (by exact @boundg2) (by decide) (by decide)

def g59 : Edges 7 := [(2,1), (3,1), (4,0), (5,4), (6,4)]

def g60 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg60 : Universal (edge g60) 5 :=
  LeafCertificates.relabel g60 PortPilot.g16 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

theorem boundg59 : Universal (edge g59) 8 :=
  combine_pieces g59 g60 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3]).get
    5 4 (by exact @boundg60) (by exact @boundg7) (by decide) (by decide)

def g54p1 : Rule (edge g54) :=
  labelled_rule g54 g2 g59 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg2) (by exact @boundg59) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 13 :=
  ScoreSeed.by_scores ([g54p2, g54p1] : List (Rule (edge g54))).get 13 6 7 (by decide) (PortOrder.turn_middle (D:=edge g54) (E:=edge g55) (by decide) middle0 (by decide))

theorem boundg53 : Universal (edge g53) 13 :=
  combine_pieces g53 g54 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 4 (by exact @boundg54) (by exact @boundg7) (by decide) (by decide)

def site061Leaves : Fin 3 ↪ Fin 16 := ⟨([10, 11, 12]).get,by decide⟩
def site061Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site061 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-133639098" g50 9 true site061Leaves g51 0 1 site061Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=13) (by exact @boundg51)
    (RootSlack.without_certificate g51 1 g53 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg53))

def g61 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,9), (13,0), (13,14), (13,15)]

def g62 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11)]

noncomputable def a8roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 8 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g62) :=
  PortOrder.labelled g62 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g2 g33 g20 g2) (PortOrder.four_bounds g2 g33 g20 g2 (by exact @boundg2) (by exact @boundg33) (by exact @boundg20) (by exact @boundg2))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g62.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g33 g20 g2) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g62))).get ([a8] : List (PortOrder.Rule (edge g62))).get 22 11 (by decide) (by decide) (by decide)

def g63 : Edges 11 := [(2,1), (3,1), (4,0), (5,4), (5,6), (5,7), (8,0), (8,9), (8,10)]

def g64 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (5,7)]

theorem boundg64 : Universal (edge g64) 12 :=
  LeafCertificates.relabel g64 PortBatch.g661 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg661) (by decide)

theorem boundg63 : Universal (edge g63) 12 :=
  combine_pieces g63 g64 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @boundg64) (by exact @boundg7) (by decide) (by decide)

def site062Leaves : Fin 3 ↪ Fin 16 := ⟨([10, 11, 12]).get,by decide⟩
def site062Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site062 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-133639108" g61 9 true site062Leaves g62 0 1 site062Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=12) (by exact @boundg62)
    (RootSlack.without_certificate g62 1 g63 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg63))

def g65 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,9), (13,0), (14,13), (15,13)]

def g66 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9)]

def g67 : Edges 12 := [(0,1), (0,5), (0,9), (2,1), (2,3), (2,4), (5,6), (7,6), (8,6), (9,10), (9,11)]

noncomputable def middle1grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g67) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g67) middle1grade 21 9 11 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (2,1,false,0), (6,5,true,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,6,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g67) (edge g56) middle1grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg56) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g68 : Edges 11 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (10,8)]

def g69 : Edges 7 := [(1,0), (1,2), (1,3), (5,4), (6,4)]

theorem boundg69 : Universal (edge g69) 8 :=
  LeafCertificates.relabel g69 g12 ([0, 1, 2, 3, 5, 4, 6]).get true (by decide) (by decide) (by exact @boundg12) (by decide)

theorem boundg68 : Universal (edge g68) 12 :=
  combine_pieces g68 g21 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg21) (by exact @boundg69) (by decide) (by decide)

def g66p0 : Rule (edge g66) :=
  labelled_rule g66 g68 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg68) (by exact @boundg2) (by decide) (by decide)

def g70 : Edges 11 := [(2,1), (3,1), (4,0), (5,4), (5,6), (5,7), (8,0), (9,8), (10,8)]

def g71 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (7,5)]

def g71p2 : Rule (edge g71) :=
  labelled_rule g71 g2 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg2) (by exact @boundg57) (by decide) (by decide)

def g71p1 : Rule (edge g71) :=
  labelled_rule g71 g26 g60 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 5 (by exact @boundg26) (by exact @boundg60) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 11 :=
  by_window ([g71p2, g71p1] : List (Rule (edge g71))).get 11 0 5 (by decide) (by decide)

theorem boundg70 : Universal (edge g70) 12 :=
  combine_pieces g70 g71 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg71) (by exact @boundg7) (by decide) (by decide)

def g66p1 : Rule (edge g66) :=
  labelled_rule g66 g2 g70 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg2) (by exact @boundg70) (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 21 :=
  ScoreSeed.by_scores ([g66p0, g66p1] : List (Rule (edge g66))).get 21 9 11 (by decide) (PortOrder.turn_middle (D:=edge g66) (E:=edge g67) (by decide) middle1 (by decide))

def site063Leaves : Fin 3 ↪ Fin 16 := ⟨([10, 11, 12]).get,by decide⟩
def site063Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site063 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-133639110" g65 9 true site063Leaves g66 0 1 site063Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=21) (C:=12) (by exact @boundg66)
    (RootSlack.without_certificate g66 1 g70 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg70))

def g72 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,9), (13,0), (13,14), (13,15)]

def g73 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11)]

def g74 : Edges 8 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7)]

theorem boundg74 : Universal (edge g74) 10 :=
  LeafCertificates.relabel g74 g4 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg4) (by decide)

noncomputable def a9roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 8 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g73) :=
  PortOrder.labelled g73 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g2 g33 g74 g2) (PortOrder.four_bounds g2 g33 g74 g2 (by exact @boundg2) (by exact @boundg33) (by exact @boundg74) (by exact @boundg2))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g73.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g33 g74 g2) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg73 : Universal (edge g73) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g73))).get ([a9] : List (PortOrder.Rule (edge g73))).get 22 11 (by decide) (by decide) (by decide)

def g75 : Edges 11 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8)]

theorem boundg75 : Universal (edge g75) 14 :=
  combine_pieces g75 g37 g33 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    14 2 (by exact @boundg37) (by exact @boundg33) (by decide) (by decide)

def site064Leaves : Fin 3 ↪ Fin 16 := ⟨([10, 11, 12]).get,by decide⟩
def site064Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site064 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-133639144" g72 9 true site064Leaves g73 0 9 site064Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=14) (by exact @boundg73)
    (RootSlack.without_certificate g73 9 g75 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 9, 10]).get
      (by decide) (by decide) (by exact @boundg75))

def g76 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,9), (13,0), (14,13), (15,13)]

def g77 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9)]

noncomputable def middle2grade : Fin 12 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g77) 21 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g77) middle2grade 21 9 10 {0}
    [(1,0,false,0), (5,0,false,0), (9,0,false,0), (2,1,false,0), (6,5,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,6,true,0), (10,9,false,0), (11,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g77) (edge g56) middle2grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg56) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g78 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,8)]

theorem boundg78 : Universal (edge g78) 12 :=
  combine_pieces g78 g22 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg22) (by exact @boundg69) (by decide) (by decide)

def g77p0 : Rule (edge g77) :=
  labelled_rule g77 g78 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg78) (by exact @boundg2) (by decide) (by decide)

def g79 : Edges 11 := [(1,0), (4,0), (5,4), (5,6), (5,7), (8,0), (9,8), (10,8)]

def g80 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6)]

def g81 : Edges 8 := [(1,0), (2,0), (5,0), (6,5), (7,5)]

def g82 : Edges 6 := [(1,0), (2,0), (3,0), (4,3), (5,3)]

theorem boundg82 : Universal (edge g82) 8 :=
  LeafCertificates.relabel g82 PortBatch.g810 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg81 : Universal (edge g81) 8 :=
  combine_pieces g81 g82 g33 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg82) (by exact @boundg33) (by decide) (by decide)

def g80p3 : Rule (edge g80) :=
  labelled_rule g80 g2 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg2) (by exact @boundg81) (by decide) (by decide)

def g80p2 : Rule (edge g80) :=
  labelled_rule g80 g26 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @boundg26) (by exact @boundg58) (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 12 :=
  by_window ([g80p3, g80p2] : List (Rule (edge g80))).get 12 0 5 (by decide) (by decide)

theorem boundg79 : Universal (edge g79) 12 :=
  combine_pieces g79 g80 g33 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg80) (by exact @boundg33) (by decide) (by decide)

def g77p2 : Rule (edge g77) :=
  labelled_rule g77 g2 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg2) (by exact @boundg79) (by decide) (by decide)

def g77p1 : Rule (edge g77) :=
  labelled_rule g77 g26 g71 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 11 (by exact @boundg26) (by exact @boundg71) (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 21 :=
  ScoreSeed.by_scores ([g77p0, g77p2, g77p1] : List (Rule (edge g77))).get 21 9 10 (by decide) middle2

def site065Leaves : Fin 3 ↪ Fin 16 := ⟨([10, 11, 12]).get,by decide⟩
def site065Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site065 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-133639146" g76 9 true site065Leaves g77 0 2 site065Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=21) (C:=12) (by exact @boundg77)
    (RootSlack.without_certificate g77 2 g79 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg79))

def g83 : Edges 16 := [(0,1), (0,12), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (8,7), (9,8), (10,8), (11,8), (13,12), (13,14), (15,14)]

def g84 : Edges 12 := [(0,1), (0,8), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10)]

def g85 : Edges 6 := [(0,1), (2,1), (2,3), (2,4)]

def g86 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg86 : Universal (edge g86) 8 :=
  LeafCertificates.relabel g86 PortBatch.g33 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

theorem boundg85 : Universal (edge g85) 8 :=
  combine_pieces g85 g86 g56 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    8 1 (by exact @boundg86) (by exact @boundg56) (by decide) (by decide)

noncomputable def a10roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 6 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 6)⟩, .inr ⟨(true,false),(1 : Fin 6)⟩, .inr ⟨(true,false),(2 : Fin 6)⟩, .inr ⟨(true,false),(3 : Fin 6)⟩, .inr ⟨(true,false),(4 : Fin 6)⟩, .inr ⟨(true,false),(5 : Fin 6)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g84) :=
  PortOrder.labelled g84 (PortOrder.four 0 4 6 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests g2 g9 g85 g2) (PortOrder.four_bounds g2 g9 g85 g2 (by exact @boundg2) (by exact @boundg9) (by exact @boundg85) (by exact @boundg2))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g84.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g9 g85 g2) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g84))).get ([a10] : List (PortOrder.Rule (edge g84))).get 22 11 (by decide) (by decide) (by decide)

def g87 : Edges 11 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (8,7), (8,9), (10,9)]

def g88 : Edges 7 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0)]

def g89 : Edges 6 := [(2,1), (2,3), (2,4), (5,0)]

theorem boundg89 : Universal (edge g89) 6 :=
  LeafCertificates.relabel g89 PortPilot.g39 ([0, 2, 1, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

def g88p1 : Rule (edge g88) :=
  labelled_rule g88 g2 g89 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg2) (by exact @boundg89) (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 12 :=
  by_window ([g88p1] : List (Rule (edge g88))).get 12 0 6 (by decide) (by decide)

theorem boundg87 : Universal (edge g87) 12 :=
  combine_pieces g87 g88 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 4 (by exact @boundg88) (by exact @boundg9) (by decide) (by decide)

def site066Leaves : Fin 3 ↪ Fin 16 := ⟨([9, 10, 11]).get,by decide⟩
def site066Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site066 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-206671575" g83 8 true site066Leaves g84 7 0 site066Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=12) (by exact @boundg84)
    (RootSlack.without_certificate g84 0 g87 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg87))

def g90 : Edges 16 := [(0,1), (0,12), (2,1), (3,2), (3,4), (5,4), (6,4), (7,1), (8,7), (9,8), (10,8), (11,8), (13,12), (13,14), (15,14)]

def g91 : Edges 12 := [(0,1), (0,8), (2,1), (3,2), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10)]

def g92 : Edges 11 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (8,7), (8,9), (10,9)]

def g93 : Edges 7 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0)]

def g94 : Edges 6 := [(1,0), (2,1), (5,0)]

theorem boundg94 : Universal (edge g94) 6 :=
  LeafCertificates.relabel g94 PortBatch.g111 ([0, 2, 5, 3, 4, 1]).get true (by decide) (by decide) (by exact @PortBatch.boundg111) (by decide)

def g93p3 : Rule (edge g93) :=
  labelled_rule g93 g94 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg94) (by exact @boundg2) (by decide) (by decide)

noncomputable def a11roles : Fin 7 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 0 2) p)) :=
  ([.inr ⟨(true,true),(0 : Fin 2)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g93) :=
  PortOrder.labelled g93 (PortOrder.four 0 3 0 2) (PortOrder.four 0 4 0 2) (PortOrder.four 0 4 0 5)
    (PortOrder.forests g2 g7 g2 g3) (PortOrder.four_bounds g2 g7 g2 g3 (by exact @boundg2) (by exact @boundg7) (by exact @boundg2) (by exact @boundg3))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g93.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g7 g2 g3) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 11 :=
  PortOrder.by_crossing ([g93p3] : List (Rule (edge g93))).get ([a11] : List (PortOrder.Rule (edge g93))).get 11 5 (by decide) (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 11 :=
  combine_pieces g92 g93 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 4 (by exact @boundg93) (by exact @boundg9) (by decide) (by decide)

def g91p0 : Rule (edge g91) :=
  labelled_rule g91 g2 g92 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg2) (by exact @boundg92) (by decide) (by decide)

theorem boundg91 : Universal (edge g91) 22 :=
  by_window ([g91p0] : List (Rule (edge g91))).get 22 0 11 (by decide) (by decide)

def site067Leaves : Fin 3 ↪ Fin 16 := ⟨([9, 10, 11]).get,by decide⟩
def site067Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site067 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-206671665" g90 8 true site067Leaves g91 7 0 site067Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=11) (by exact @boundg91)
    (RootSlack.without_certificate g91 0 g92 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg92))

def g95 : Edges 16 := [(0,1), (0,12), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (8,7), (9,8), (10,8), (11,8), (13,12), (13,14), (15,14)]

def g96 : Edges 12 := [(0,1), (0,8), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10)]

def g97 : Edges 11 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (8,7), (8,9), (10,9)]

def g98 : Edges 7 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0)]

def g98p3 : Rule (edge g98) :=
  labelled_rule g98 g2 g94 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg2) (by exact @boundg94) (by decide) (by decide)

def g98p2 : Rule (edge g98) :=
  labelled_rule g98 g26 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2)]).get
    4 4 (by exact @boundg26) (by exact @boundg7) (by decide) (by decide)

theorem boundg98 : Universal (edge g98) 10 :=
  by_window ([g98p3, g98p2] : List (Rule (edge g98))).get 10 0 4 (by decide) (by decide)

theorem boundg97 : Universal (edge g97) 11 :=
  combine_pieces g97 g98 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @boundg98) (by exact @boundg9) (by decide) (by decide)

def g96p0 : Rule (edge g96) :=
  labelled_rule g96 g2 g97 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg2) (by exact @boundg97) (by decide) (by decide)

theorem boundg96 : Universal (edge g96) 22 :=
  by_window ([g96p0] : List (Rule (edge g96))).get 22 0 11 (by decide) (by decide)

def site068Leaves : Fin 3 ↪ Fin 16 := ⟨([9, 10, 11]).get,by decide⟩
def site068Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site068 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-206671685" g95 8 true site068Leaves g96 7 0 site068Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=11) (by exact @boundg96)
    (RootSlack.without_certificate g96 0 g97 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg97))

def g99 : Edges 16 := [(0,1), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (8,7), (9,8), (10,8), (11,8), (12,0), (12,13), (14,13), (14,15)]

def g100 : Edges 12 := [(0,1), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (8,0), (8,9), (10,9), (10,11)]

def g101 : Edges 11 := [(0,1), (2,3), (4,3), (5,3), (6,1), (7,0), (7,8), (9,8), (9,10)]

def g102 : Edges 7 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6)]

def g103 : Edges 4 := [(0,1), (2,1), (2,3)]

theorem boundg103 : Universal (edge g103) 4 :=
  LeafCertificates.relabel g103 g9 ([3, 2, 1, 0]).get false (by decide) (by decide) (by exact @boundg9) (by decide)

def g102p0 : Rule (edge g102) :=
  labelled_rule g102 g103 g3 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg103) (by exact @boundg3) (by decide) (by decide)

def g104 : Edges 6 := [(0,1), (2,1), (3,0), (4,5)]

theorem boundg104 : Universal (edge g104) 6 :=
  LeafCertificates.relabel g104 PortPilot.g82 ([0, 1, 2, 3, 5, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg82) (by decide)

def g102p4 : Rule (edge g102) :=
  labelled_rule g102 g104 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    6 0 (by exact @boundg104) (by exact @boundg2) (by decide) (by decide)

theorem boundg102 : Universal (edge g102) 8 :=
  by_window ([g102p0, g102p4] : List (Rule (edge g102))).get 8 4 0 (by decide) (by decide)

theorem boundg101 : Universal (edge g101) 12 :=
  combine_pieces g101 g21 g102 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg21) (by exact @boundg102) (by decide) (by decide)

def g100p2 : Rule (edge g100) :=
  labelled_rule g100 g2 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg2) (by exact @boundg101) (by decide) (by decide)

def g105 : Edges 7 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0)]

def g106 : Edges 6 := [(1,2), (3,2), (4,2), (5,0)]

theorem boundg106 : Universal (edge g106) 6 :=
  LeafCertificates.relabel g106 g89 ([5, 1, 2, 3, 4, 0]).get true (by decide) (by decide) (by exact @boundg89) (by decide)

def g105p1 : Rule (edge g105) :=
  labelled_rule g105 g2 g106 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg2) (by exact @boundg106) (by decide) (by decide)

def g105p2 : Rule (edge g105) :=
  labelled_rule g105 g7 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2]).get
    4 4 (by exact @boundg7) (by exact @boundg7) (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 10 :=
  by_window ([g105p1, g105p2] : List (Rule (edge g105))).get 10 0 4 (by decide) (by decide)

def g100p0 : Rule (edge g100) :=
  labelled_rule g100 g103 g105 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 10 (by exact @boundg103) (by exact @boundg105) (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 20 :=
  by_window ([g100p2, g100p0] : List (Rule (edge g100))).get 20 0 10 (by decide) (by decide)

def site069Leaves : Fin 3 ↪ Fin 16 := ⟨([9, 10, 11]).get,by decide⟩
def site069Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site069 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-206672754" g99 8 true site069Leaves g100 7 2 site069Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=12) (by exact @boundg100)
    (RootSlack.without_certificate g100 2 g101 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg101))

def g107 : Edges 16 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (8,7), (9,8), (10,8), (11,8), (12,0), (12,13), (14,13), (14,15)]

def g108 : Edges 12 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (8,0), (8,9), (10,9), (10,11)]

def g109 : Edges 11 := [(0,1), (3,2), (3,4), (3,5), (6,1), (7,0), (7,8), (9,8), (9,10)]

theorem boundg109 : Universal (edge g109) 12 :=
  combine_pieces g109 g22 g102 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg22) (by exact @boundg102) (by decide) (by decide)

def g108p2 : Rule (edge g108) :=
  labelled_rule g108 g2 g109 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg2) (by exact @boundg109) (by decide) (by decide)

noncomputable def a12roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 6 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 6)⟩, .inr ⟨(true,false),(1 : Fin 6)⟩, .inr ⟨(true,false),(2 : Fin 6)⟩, .inr ⟨(true,false),(3 : Fin 6)⟩, .inr ⟨(true,false),(4 : Fin 6)⟩, .inr ⟨(true,false),(5 : Fin 6)⟩, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g108) :=
  PortOrder.labelled g108 (PortOrder.four 4 0 6 0) (PortOrder.four 4 0 8 0) (PortOrder.four 10 0 8 0)
    (PortOrder.forests g103 g2 g85 g2) (PortOrder.four_bounds g103 g2 g85 g2 (by exact @boundg103) (by exact @boundg2) (by exact @boundg85) (by exact @boundg2))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g108.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g103 g2 g85 g2) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg108 : Universal (edge g108) 22 :=
  PortOrder.by_crossing ([g108p2] : List (Rule (edge g108))).get ([a12] : List (PortOrder.Rule (edge g108))).get 22 11 (by decide) (by decide) (by decide)

def site070Leaves : Fin 3 ↪ Fin 16 := ⟨([9, 10, 11]).get,by decide⟩
def site070Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site070 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-206672818" g107 8 true site070Leaves g108 7 2 site070Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=12) (by exact @boundg108)
    (RootSlack.without_certificate g108 2 g109 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg109))

def g110 : Edges 16 := [(0,1), (2,1), (3,2), (3,4), (5,4), (6,4), (7,1), (8,7), (9,8), (10,8), (11,8), (12,0), (12,13), (14,13), (14,15)]

def g111 : Edges 12 := [(0,1), (2,1), (3,2), (3,4), (5,4), (6,4), (7,1), (8,0), (8,9), (10,9), (10,11)]

def g112 : Edges 11 := [(0,1), (2,1), (4,3), (5,3), (6,1), (7,0), (7,8), (9,8), (9,10)]

def g113 : Edges 8 := [(0,1), (2,1), (3,1), (4,0), (4,5), (6,5), (6,7)]

theorem boundg113 : Universal (edge g113) 11 :=
  LeafCertificates.relabel g113 g24 ([1, 2, 3, 4, 0, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg24) (by decide)

theorem boundg112 : Universal (edge g112) 12 :=
  combine_pieces g112 g113 g7 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg113) (by exact @boundg7) (by decide) (by decide)

def g111p3 : Rule (edge g111) :=
  labelled_rule g111 g2 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg2) (by exact @boundg112) (by decide) (by decide)

def g111p2 : Rule (edge g111) :=
  labelled_rule g111 g21 g102 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 8 (by exact @boundg21) (by exact @boundg102) (by decide) (by decide)

def g111p0 : Rule (edge g111) :=
  labelled_rule g111 g103 g93 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 11 (by exact @boundg103) (by exact @boundg93) (by decide) (by decide)

theorem boundg111 : Universal (edge g111) 17 :=
  by_window ([g111p3, g111p2, g111p0] : List (Rule (edge g111))).get 17 0 8 (by decide) (by decide)

def site071Leaves : Fin 3 ↪ Fin 16 := ⟨([9, 10, 11]).get,by decide⟩
def site071Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site071 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-206673138" g110 8 true site071Leaves g111 7 3 site071Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=17) (C:=12) (by exact @boundg111)
    (RootSlack.without_certificate g111 3 g112 ([0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg112))

end SumnerLocal.ThreeArmBounds.Pivot.ForkSavingsGroup3
