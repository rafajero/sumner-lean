import Sumner_ForkSavingsLabels
import Sumner_RootSlackLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkSavingsGroup5
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,9), (13,0), (14,13), (15,13)]

def g1 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9)]

def g2 : Edges 12 := [(0,1), (0,5), (0,9), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (9,10), (9,11)]

def g3 : Edges 1 := []

theorem boundg3 : Universal (edge g3) 1 :=
  LeafCertificates.relabel g3 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g2) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2) middle0grade 20 9 11 {5}
    [(0,5,false,0), (6,5,true,0), (7,5,true,0), (1,0,true,0), (9,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (10,9,true,0), (11,9,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2) (edge g3) middle0grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g4 : Edges 0 := []

def g5 : Edges 11 := [(4,0), (5,4), (6,4), (7,4), (8,0), (9,8), (10,8)]

theorem boundg4 : Universal (edge g4) 0 :=
  LeafCertificates.relabel g4 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g6 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5)]

def g7 : Edges 3 := []

theorem boundg6 : Universal (edge g6) 11 :=
  LeafCertificates.relabel g6 PortBatch.g775 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg775) (by decide)

theorem boundg7 : Universal (edge g7) 3 :=
  LeafCertificates.relabel g7 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg5 : Universal (edge g5) 11 :=
  combine_pieces g5 g6 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g1p1 : Rule (edge g1) :=
  labelled_rule g1 g4 g5 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

def g8 : Edges 11 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (9,8), (10,8)]

def g9 : Edges 4 := [(0,1), (0,2), (0,3)]

def g10 : Edges 7 := [(1,0), (2,0), (3,0), (5,4), (6,4)]

theorem boundg9 : Universal (edge g9) 6 :=
  LeafCertificates.relabel g9 PortPilot.g40 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg10 : Universal (edge g10) 8 :=
  LeafCertificates.relabel g10 PortBatch.g655 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg8 : Universal (edge g8) 12 :=
  combine_pieces g8 g9 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

def g1p0 : Rule (edge g1) :=
  labelled_rule g1 g8 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg8) (by exact @boundg4) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 20 :=
  ScoreSeed.by_scores ([g1p1, g1p0] : List (Rule (edge g1))).get 20 8 10 (by decide) (PortOrder.turn_middle (D:=edge g1) (E:=edge g2) (by decide) middle0 (by decide))

def site090Leaves : Fin 3 ↪ Fin 16 := ⟨([6, 7, 8]).get,by decide⟩
def site090Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site090 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-226807540" g0 5 true site090Leaves g1 0 1 site090Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=11) (by exact @boundg1)
    (RootSlack.without_certificate g1 1 g5 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg5))

def site091Leaves : Fin 3 ↪ Fin 16 := ⟨([10, 11, 12]).get,by decide⟩
def site091Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site091 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-226807540" g0 9 true site091Leaves g1 0 1 site091Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=11) (by exact @boundg1)
    (RootSlack.without_certificate g1 1 g5 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg5))

def g11 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,9), (13,0), (13,14), (13,15)]

def g12 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11)]

def g13 : Edges 12 := [(0,1), (0,5), (0,9), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (10,9), (11,9)]

noncomputable def middle1grade : Fin 12 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g13) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g13) middle1grade 20 8 11 {1}
    [(0,1,false,0), (2,1,true,0), (5,0,true,0), (9,0,true,0), (6,5,true,0), (7,5,true,0), (10,9,false,0), (11,9,false,0), (8,5,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g13) (edge g3) middle1grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g14 : Edges 11 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (8,10)]

def g15 : Edges 4 := [(1,0), (2,0), (3,0)]

def g16 : Edges 7 := [(1,0), (2,0), (3,0), (4,5), (4,6)]

theorem boundg15 : Universal (edge g15) 6 :=
  LeafCertificates.relabel g15 g9 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg9) (by decide)

theorem boundg16 : Universal (edge g16) 8 :=
  LeafCertificates.relabel g16 PortBatch.g652 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem boundg14 : Universal (edge g14) 12 :=
  combine_pieces g14 g15 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg15) (by exact @boundg16) (by decide) (by decide)

def g12p0 : Rule (edge g12) :=
  labelled_rule g12 g14 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg14) (by exact @boundg4) (by decide) (by decide)

def g17 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5)]

def g18 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5)]

def g19 : Edges 2 := []

def g20 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg20 : Universal (edge g20) 7 :=
  LeafCertificates.relabel g20 PortPilot.g3 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

def g18p1 : Rule (edge g18) :=
  labelled_rule g18 g7 g20 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 7 (by exact @boundg7) (by exact @boundg20) (by decide) (by decide)

def g21 : Edges 8 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,4), (7,4)]

theorem boundg21 : Universal (edge g21) 11 :=
  LeafCertificates.relabel g21 g6 ([0, 5, 6, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg6) (by decide)

def g18p2 : Rule (edge g18) :=
  labelled_rule g18 g4 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg4) (by exact @boundg21) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 14 :=
  by_window ([g18p1, g18p2] : List (Rule (edge g18))).get 14 0 7 (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 2 :=
  LeafCertificates.relabel g19 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg17 : Universal (edge g17) 14 :=
  combine_pieces g17 g18 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    14 2 (by exact @boundg18) (by exact @boundg19) (by decide) (by decide)

def g12p9 : Rule (edge g12) :=
  labelled_rule g12 g4 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg4) (by exact @boundg17) (by decide) (by decide)

def g22 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

def g23 : Edges 7 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg23 : Universal (edge g23) 7 :=
  combine_pieces g23 g20 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    7 2 (by exact @boundg20) (by exact @boundg19) (by decide) (by decide)

def g22p5 : Rule (edge g22) :=
  labelled_rule g22 g4 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg23) (by decide) (by decide)

def g24 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg24 : Universal (edge g24) 6 :=
  LeafCertificates.relabel g24 g15 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg15) (by decide)

def g22p1 : Rule (edge g22) :=
  labelled_rule g22 g7 g24 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 6 (by exact @boundg7) (by exact @boundg24) (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 12 :=
  by_window ([g22p5, g22p1] : List (Rule (edge g22))).get 12 0 6 (by decide) (by decide)

def g12p1 : Rule (edge g12) :=
  labelled_rule g12 g7 g22 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 12 (by exact @boundg7) (by exact @boundg22) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 20 :=
  ScoreSeed.by_scores ([g12p0, g12p9, g12p1] : List (Rule (edge g12))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g12) (E:=edge g13) (by decide) middle1 (by decide))

def site092Leaves : Fin 3 ↪ Fin 16 := ⟨([2, 3, 4]).get,by decide⟩
def site092Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site092 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-226807568" g11 1 true site092Leaves g12 0 9 site092Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=14) (by exact @boundg12)
    (RootSlack.without_certificate g12 9 g17 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 9, 10]).get
      (by decide) (by decide) (by exact @boundg17))

def site093Leaves : Fin 3 ↪ Fin 16 := ⟨([6, 7, 8]).get,by decide⟩
def site093Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site093 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-226807568" g11 5 true site093Leaves g12 0 9 site093Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=14) (by exact @boundg12)
    (RootSlack.without_certificate g12 9 g17 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 9, 10]).get
      (by decide) (by decide) (by exact @boundg17))

def site094Leaves : Fin 3 ↪ Fin 16 := ⟨([10, 11, 12]).get,by decide⟩
def site094Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site094 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-226807568" g11 9 true site094Leaves g12 0 9 site094Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=14) (by exact @boundg12)
    (RootSlack.without_certificate g12 9 g17 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 9, 10]).get
      (by decide) (by decide) (by exact @boundg17))

def g25 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (7,10), (11,0), (12,11), (13,12), (14,12), (15,12)]

def g26 : Edges 12 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (7,10), (11,0)]

def g27 : Edges 2 := [(1,0)]

def g28 : Edges 8 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7)]

theorem boundg27 : Universal (edge g27) 2 :=
  LeafCertificates.relabel g27 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

theorem boundg28 : Universal (edge g28) 10 :=
  LeafCertificates.relabel g28 PortBatch.g541 ([1, 0, 2, 3, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg541) (by decide)

noncomputable def a0roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 8 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 2)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g26) :=
  PortOrder.labelled g26 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g4 g27 g28 g4) (PortOrder.four_bounds g4 g27 g28 g4 (by exact @boundg4) (by exact @boundg27) (by exact @boundg28) (by exact @boundg4))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g26.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g27 g28 g4) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g26))).get ([a0] : List (PortOrder.Rule (edge g26))).get 22 11 (by decide) (by decide) (by decide)

def g29 : Edges 11 := [(1,0), (1,2), (6,2), (6,7), (6,8), (6,9), (10,0)]

def g30 : Edges 8 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0)]

theorem boundg30 : Universal (edge g30) 14 :=
  LeafCertificates.relabel g30 PortBatch.g668 ([2, 1, 0, 4, 5, 6, 7, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg668) (by decide)

theorem boundg29 : Universal (edge g29) 14 :=
  combine_pieces g29 g30 g7 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 3 (by exact @boundg30) (by exact @boundg7) (by decide) (by decide)

def site095Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site095Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site095 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-313771263" g25 12 true site095Leaves g26 11 3 site095Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=14) (by exact @boundg26)
    (RootSlack.without_certificate g26 3 g29 ([0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg29))

def g31 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,7), (9,7), (10,7), (11,0), (11,12), (13,12), (14,12), (15,12)]

def g32 : Edges 12 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (9,8), (10,8), (11,8)]

noncomputable def middle2grade : Fin 12 → ℕ := ([0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g32) 22 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g32) middle2grade 22 9 12 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g32) (edge g3) middle2grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g33 : Edges 11 := [(1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (9,7), (10,7)]

def g34 : Edges 7 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3)]

theorem boundg34 : Universal (edge g34) 12 :=
  LeafCertificates.relabel g34 PortBatch.g613 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg613) (by decide)

theorem boundg33 : Universal (edge g33) 13 :=
  combine_pieces g33 g34 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @boundg34) (by exact @boundg9) (by decide) (by decide)

def g32p2 : Rule (edge g32) :=
  labelled_rule g32 g33 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg33) (by exact @boundg4) (by decide) (by decide)

def g35 : Edges 11 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (8,7), (9,7), (10,7)]

theorem boundg35 : Universal (edge g35) 13 :=
  LeafCertificates.relabel g35 g33 ([1, 0, 6, 7, 8, 9, 10, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg33) (by decide)

def g32p7 : Rule (edge g32) :=
  labelled_rule g32 g4 g35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg35) (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 22 :=
  ScoreSeed.by_scores ([g32p2, g32p7] : List (Rule (edge g32))).get 22 9 12 (by decide) middle2

def site096Leaves : Fin 3 ↪ Fin 16 := ⟨([8, 9, 10]).get,by decide⟩
def site096Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site096 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-313771277" g31 7 true site096Leaves g32 2 7 site096Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=13) (by exact @boundg32)
    (RootSlack.without_certificate g32 7 g35 ([0, 1, 2, 3, 4, 5, 6, 0, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg35))

def g36 : Edges 16 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,2), (8,7), (9,7), (10,7), (11,0), (11,12), (13,12), (14,12), (15,12)]

def g37 : Edges 12 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,0), (7,8), (9,8), (10,8), (11,8)]

def g38 : Edges 12 := [(0,1), (0,7), (2,1), (2,3), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (8,11)]

noncomputable def middle3grade : Fin 12 → ℕ := ([0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g38) 21 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g38) middle3grade 21 8 10 {3}
    [(2,3,false,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g38) (edge g3) middle3grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g39 : Edges 11 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,0)]

def g40 : Edges 8 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,0)]

def g41 : Edges 7 := [(2,1), (3,2), (4,2), (5,2), (6,0)]

theorem boundg41 : Universal (edge g41) 7 :=
  LeafCertificates.relabel g41 PortPilot.g9 ([6, 5, 1, 2, 3, 4, 0]).get true (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

def g40p1 : Rule (edge g40) :=
  labelled_rule g40 g4 g41 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg41) (by decide) (by decide)

def g42 : Edges 4 := [(1,0), (1,2), (3,0)]

theorem boundg42 : Universal (edge g42) 4 :=
  LeafCertificates.relabel g42 PortBatch.g8 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g40p3 : Rule (edge g40) :=
  labelled_rule g40 g7 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3)]).get
    3 4 (by exact @boundg7) (by exact @boundg42) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 10 :=
  by_window ([g40p1, g40p3] : List (Rule (edge g40))).get 10 0 4 (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 11 :=
  combine_pieces g39 g40 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @boundg40) (by exact @boundg7) (by decide) (by decide)

def g37p8 : Rule (edge g37) :=
  labelled_rule g37 g39 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg39) (by exact @boundg4) (by decide) (by decide)

def g43 : Edges 11 := [(2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7)]

def g44 : Edges 6 := [(1,0), (1,2), (3,2), (4,2), (5,2)]

theorem boundg44 : Universal (edge g44) 10 :=
  LeafCertificates.relabel g44 PortBatch.g546 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg546) (by decide)

theorem boundg43 : Universal (edge g43) 13 :=
  combine_pieces g43 g44 g20 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 7 (by exact @boundg44) (by exact @boundg20) (by decide) (by decide)

def g37p1 : Rule (edge g37) :=
  labelled_rule g37 g4 g43 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg43) (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 21 :=
  ScoreSeed.by_scores ([g37p8, g37p1] : List (Rule (edge g37))).get 21 10 12 (by decide) (PortOrder.turn_middle (D:=edge g37) (E:=edge g38) (by decide) middle3 (by decide))

def site097Leaves : Fin 3 ↪ Fin 16 := ⟨([4, 5, 6]).get,by decide⟩
def site097Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site097 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-313771315" g36 3 true site097Leaves g37 2 1 site097Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=21) (C:=13) (by exact @boundg37)
    (RootSlack.without_certificate g37 1 g43 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg43))

def site098Leaves : Fin 3 ↪ Fin 16 := ⟨([8, 9, 10]).get,by decide⟩
def site098Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site098 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-313771315" g36 7 true site098Leaves g37 2 1 site098Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=21) (C:=13) (by exact @boundg37)
    (RootSlack.without_certificate g37 1 g43 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg43))

def g45 : Edges 16 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (9,7), (10,7), (12,11), (12,13), (12,14), (12,15)]

def g46 : Edges 12 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (8,9), (8,10), (8,11)]

theorem boundg46 : Universal (edge g46) 22 :=
  LeafCertificates.relabel g46 g32 ([1, 0, 7, 8, 9, 10, 11, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg32) (by decide)

def g47 : Edges 11 := [(0,1), (0,6), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10)]

theorem boundg47 : Universal (edge g47) 13 :=
  LeafCertificates.relabel g47 g35 ([1, 0, 7, 8, 9, 10, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg35) (by decide)

def site099Leaves : Fin 3 ↪ Fin 16 := ⟨([8, 9, 10]).get,by decide⟩
def site099Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site099 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-314688476" g45 7 true site099Leaves g46 1 2 site099Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=13) (by exact @boundg46)
    (RootSlack.without_certificate g46 2 g47 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg47))

def g48 : Edges 16 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (9,7), (10,7), (12,11), (13,12), (14,12), (15,12)]

def g49 : Edges 12 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (9,8), (10,8), (11,8)]

theorem boundg49 : Universal (edge g49) 21 :=
  LeafCertificates.relabel g49 g37 ([1, 0, 7, 8, 9, 10, 11, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg37) (by decide)

def g50 : Edges 11 := [(1,0), (1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (9,7), (10,7)]

theorem boundg50 : Universal (edge g50) 13 :=
  LeafCertificates.relabel g50 g43 ([0, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg43) (by decide)

def site100Leaves : Fin 3 ↪ Fin 16 := ⟨([8, 9, 10]).get,by decide⟩
def site100Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site100 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-314688479" g48 7 true site100Leaves g49 1 0 site100Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=21) (C:=13) (by exact @boundg49)
    (RootSlack.without_certificate g49 0 g50 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg50))

def g51 : Edges 12 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (9,7), (10,7)]

def g52 : Edges 12 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,0)]

noncomputable def middle4grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g52) 20 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g52) middle4grade 20 7 10 {7}
    [(1,7,false,0), (0,1,true,0), (2,1,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (8,7,true,0), (11,0,false,0), (9,7,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g52) (edge g3) middle4grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g53 : Edges 11 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6)]

def g54 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]

def g55 : Edges 6 := [(0,5), (2,1), (3,1), (4,1)]

theorem boundg54 : Universal (edge g54) 8 :=
  LeafCertificates.relabel g54 PortBatch.g84 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg55 : Universal (edge g55) 6 :=
  LeafCertificates.relabel g55 PortPilot.g39 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

theorem boundg53 : Universal (edge g53) 11 :=
  combine_pieces g53 g54 g55 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 6 (by exact @boundg54) (by exact @boundg55) (by decide) (by decide)

def g51p1 : Rule (edge g51) :=
  labelled_rule g51 g53 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg53) (by exact @boundg4) (by decide) (by decide)

def g56 : Edges 11 := [(0,1), (0,10), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6)]

def g57 : Edges 7 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2)]

def g58 : Edges 6 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg58 : Universal (edge g58) 7 :=
  LeafCertificates.relabel g58 PortBatch.g373 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg373) (by decide)

def g57p0 : Rule (edge g57) :=
  labelled_rule g57 g4 g58 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg4) (by exact @boundg58) (by decide) (by decide)

def g59 : Edges 3 := [(0,1), (0,2)]

theorem boundg59 : Universal (edge g59) 4 :=
  LeafCertificates.relabel g59 PortPilot.g36 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

def g57p2 : Rule (edge g57) :=
  labelled_rule g57 g7 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2)]).get
    3 4 (by exact @boundg7) (by exact @boundg59) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 10 :=
  by_window ([g57p0, g57p2] : List (Rule (edge g57))).get 10 0 4 (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 13 :=
  combine_pieces g56 g57 g15 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg57) (by exact @boundg15) (by decide) (by decide)

def g51p2 : Rule (edge g51) :=
  labelled_rule g51 g4 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg56) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 20 :=
  ScoreSeed.by_scores ([g51p1, g51p2] : List (Rule (edge g51))).get 20 9 12 (by decide) (PortOrder.turn_middle (D:=edge g51) (E:=edge g52) (by decide) middle4 (by decide))

def site101Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site101Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site101 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-314688479" g48 12 true site101Leaves g51 11 2 site101Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=13) (by exact @boundg51)
    (RootSlack.without_certificate g51 2 g56 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg56))

def g60 : Edges 16 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,7), (9,7), (10,7), (11,0), (11,12), (12,13), (12,14), (12,15)]

def g61 : Edges 12 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (7,8), (7,9), (7,10)]

def g62 : Edges 11 := [(0,10), (1,2), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9)]

def g63 : Edges 6 := [(0,5), (1,2), (1,3), (1,4)]

theorem boundg63 : Universal (edge g63) 6 :=
  LeafCertificates.relabel g63 g55 ([5, 1, 2, 3, 4, 0]).get true (by decide) (by decide) (by exact @boundg55) (by decide)

theorem boundg62 : Universal (edge g62) 11 :=
  combine_pieces g62 g54 g63 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 6 (by exact @boundg54) (by exact @boundg63) (by decide) (by decide)

def g61p1 : Rule (edge g61) :=
  labelled_rule g61 g62 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg62) (by exact @boundg4) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 22 :=
  by_window ([g61p1] : List (Rule (edge g61))).get 22 11 0 (by decide) (by decide)

def g64 : Edges 11 := [(0,1), (0,10), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (6,9)]

theorem boundg64 : Universal (edge g64) 13 :=
  LeafCertificates.relabel g64 g47 ([0, 6, 2, 3, 4, 5, 7, 8, 9, 10, 1]).get false (by decide) (by decide) (by exact @boundg47) (by decide)

def site102Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site102Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site102 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-314689652" g60 12 false site102Leaves g61 11 2 site102Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=13) (by exact @boundg61)
    (RootSlack.without_certificate g61 2 g64 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg64))

def g65 : Edges 16 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (12,13), (14,13), (15,13)]

def g66 : Edges 12 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11)]

def g67 : Edges 11 := [(0,1), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10)]

theorem boundg67 : Universal (edge g67) 11 :=
  LeafCertificates.relabel g67 g53 ([10, 0, 1, 2, 3, 4, 5, 7, 6, 8, 9]).get true (by decide) (by decide) (by exact @boundg53) (by decide)

def g66p0 : Rule (edge g66) :=
  labelled_rule g66 g4 g67 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg4) (by exact @boundg67) (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 22 :=
  by_window ([g66p0] : List (Rule (edge g66))).get 22 0 11 (by decide) (by decide)

def site103Leaves : Fin 3 ↪ Fin 16 := ⟨([3, 4, 5]).get,by decide⟩
def site103Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site103 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-327277336" g65 2 false site103Leaves g66 1 0 site103Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=11) (by exact @boundg66)
    (RootSlack.without_certificate g66 0 g67 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg67))

def g68 : Edges 16 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (13,12), (13,14), (13,15)]

def g69 : Edges 12 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9)]

noncomputable def middle5grade : Fin 12 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g69) 21 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g69) middle5grade 21 8 10 {1}
    [(0,1,false,0), (3,0,true,0), (8,0,true,0), (4,3,false,0), (9,8,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (10,9,false,0), (11,9,false,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g69) (edge g3) middle5grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g70 : Edges 11 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8)]

theorem boundg70 : Universal (edge g70) 11 :=
  LeafCertificates.relabel g70 g62 ([10, 0, 1, 2, 3, 4, 5, 7, 6, 8, 9]).get true (by decide) (by decide) (by exact @boundg62) (by decide)

def g69p0 : Rule (edge g69) :=
  labelled_rule g69 g4 g70 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg4) (by exact @boundg70) (by decide) (by decide)

def g71 : Edges 11 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8)]

def g72 : Edges 7 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4)]

def g73 : Edges 6 := [(0,1), (2,3), (4,3), (5,3)]

theorem boundg73 : Universal (edge g73) 6 :=
  LeafCertificates.relabel g73 g63 ([5, 0, 2, 1, 3, 4]).get true (by decide) (by decide) (by exact @boundg63) (by decide)

def g72p0 : Rule (edge g72) :=
  labelled_rule g72 g4 g73 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg73) (by decide) (by decide)

def g74 : Edges 3 := [(0,1), (1,2)]

def g75 : Edges 3 := [(1,0), (2,0)]

theorem boundg74 : Universal (edge g74) 3 :=
  LeafCertificates.relabel g74 PortPilot.g22 ([2, 0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

theorem boundg75 : Universal (edge g75) 4 :=
  LeafCertificates.relabel g75 g59 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg59) (by decide)

def g72p3 : Rule (edge g72) :=
  labelled_rule g72 g74 g75 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    3 4 (by exact @boundg74) (by exact @boundg75) (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 9 :=
  by_window ([g72p0, g72p3] : List (Rule (edge g72))).get 9 0 4 (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 13 :=
  combine_pieces g71 g72 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 6 (by exact @boundg72) (by exact @boundg9) (by decide) (by decide)

def g69p3 : Rule (edge g69) :=
  labelled_rule g69 g71 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg71) (by exact @boundg4) (by decide) (by decide)

theorem boundg69 : Universal (edge g69) 21 :=
  ScoreSeed.by_scores ([g69p0, g69p3] : List (Rule (edge g69))).get 21 8 10 (by decide) middle5

def site104Leaves : Fin 3 ↪ Fin 16 := ⟨([3, 4, 5]).get,by decide⟩
def site104Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site104 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-327277337" g68 2 false site104Leaves g69 1 0 site104Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=21) (C:=11) (by exact @boundg69)
    (RootSlack.without_certificate g69 0 g70 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg70))

def g76 : Edges 16 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (12,15)]

def g77 : Edges 12 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8)]

noncomputable def middle6grade : Fin 12 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g77) 21 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g77) middle6grade 21 8 10 {1}
    [(0,1,false,0), (3,0,true,0), (8,0,true,0), (4,3,false,0), (9,8,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (10,8,false,0), (11,8,false,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g77) (edge g3) middle6grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g78 : Edges 11 := [(0,1), (3,2), (3,4), (3,5), (3,6), (8,7), (9,7), (10,7)]

theorem boundg78 : Universal (edge g78) 11 :=
  LeafCertificates.relabel g78 g70 ([0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]).get false (by decide) (by decide) (by exact @boundg70) (by decide)

def g77p0 : Rule (edge g77) :=
  labelled_rule g77 g4 g78 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg4) (by exact @boundg78) (by decide) (by decide)

def g79 : Edges 11 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (8,7), (9,7), (10,7)]

def g80 : Edges 7 := [(0,1), (0,3), (1,2), (4,3), (5,3), (6,3)]

theorem boundg80 : Universal (edge g80) 11 :=
  LeafCertificates.relabel g80 PortBatch.g623 ([1, 0, 6, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg623) (by decide)

theorem boundg79 : Universal (edge g79) 13 :=
  combine_pieces g79 g80 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 6 (by exact @boundg80) (by exact @boundg9) (by decide) (by decide)

def g77p3 : Rule (edge g77) :=
  labelled_rule g77 g79 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg79) (by exact @boundg4) (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 21 :=
  ScoreSeed.by_scores ([g77p0, g77p3] : List (Rule (edge g77))).get 21 8 10 (by decide) middle6

def site105Leaves : Fin 3 ↪ Fin 16 := ⟨([3, 4, 5]).get,by decide⟩
def site105Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site105 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-327287760" g76 2 false site105Leaves g77 1 0 site105Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=21) (C:=11) (by exact @boundg77)
    (RootSlack.without_certificate g77 0 g78 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg78))

def g81 : Edges 16 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (13,12), (14,12), (15,12)]

def g82 : Edges 12 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11)]

noncomputable def middle7grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g82) 20 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g82) middle7grade 20 7 10 {8}
    [(0,8,false,0), (1,0,true,0), (3,0,true,0), (4,3,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (2,1,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g82) (edge g3) middle7grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g83 : Edges 11 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10)]

theorem boundg83 : Universal (edge g83) 11 :=
  LeafCertificates.relabel g83 g67 ([0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]).get false (by decide) (by decide) (by exact @boundg67) (by decide)

def g82p0 : Rule (edge g82) :=
  labelled_rule g82 g4 g83 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg4) (by exact @boundg83) (by decide) (by decide)

def g84 : Edges 11 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10)]

def g85 : Edges 7 := [(0,1), (0,3), (1,2), (3,4), (3,5), (3,6)]

theorem boundg85 : Universal (edge g85) 9 :=
  LeafCertificates.relabel g85 PortBatch.g287 ([1, 0, 6, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg287) (by decide)

theorem boundg84 : Universal (edge g84) 13 :=
  combine_pieces g84 g85 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 6 (by exact @boundg85) (by exact @boundg9) (by decide) (by decide)

def g82p3 : Rule (edge g82) :=
  labelled_rule g82 g84 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg84) (by exact @boundg4) (by decide) (by decide)

theorem boundg82 : Universal (edge g82) 20 :=
  ScoreSeed.by_scores ([g82p0, g82p3] : List (Rule (edge g82))).get 20 7 10 (by decide) middle7

def site106Leaves : Fin 3 ↪ Fin 16 := ⟨([3, 4, 5]).get,by decide⟩
def site106Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site106 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-327287763" g81 2 false site106Leaves g82 1 0 site106Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=11) (by exact @boundg82)
    (RootSlack.without_certificate g82 0 g83 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg83))

def g86 : Edges 12 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8)]

noncomputable def middle8grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g86) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g86) middle8grade 20 9 11 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (4,2,true,0), (6,1,false,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g86) (edge g3) middle8grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g87 : Edges 11 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0)]

def g88 : Edges 8 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0)]

def g89 : Edges 6 := [(1,2), (1,3), (1,4), (5,0)]

theorem boundg89 : Universal (edge g89) 6 :=
  LeafCertificates.relabel g89 g73 ([0, 3, 2, 4, 5, 1]).get true (by decide) (by decide) (by exact @boundg73) (by decide)

def g88p1 : Rule (edge g88) :=
  labelled_rule g88 g3 g89 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg3) (by exact @boundg89) (by decide) (by decide)

def g90 : Edges 4 := [(1,0), (2,1), (3,0)]

theorem boundg90 : Universal (edge g90) 4 :=
  LeafCertificates.relabel g90 PortPilot.g29 ([1, 0, 3, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g88p2 : Rule (edge g88) :=
  labelled_rule g88 g90 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 3 (by exact @boundg90) (by exact @boundg7) (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 10 :=
  by_window ([g88p1, g88p2] : List (Rule (edge g88))).get 10 1 3 (by decide) (by decide)

theorem boundg87 : Universal (edge g87) 11 :=
  combine_pieces g87 g88 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @boundg88) (by exact @boundg7) (by decide) (by decide)

def g86p8 : Rule (edge g86) :=
  labelled_rule g86 g87 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg87) (by exact @boundg4) (by decide) (by decide)

def g91 : Edges 10 := [(1,2), (1,3), (1,4), (5,0), (5,6), (7,6), (8,6), (9,6)]

theorem boundg91 : Universal (edge g91) 12 :=
  combine_pieces g91 g44 g9 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 6 (by exact @boundg44) (by exact @boundg9) (by decide) (by decide)

def g86p1 : Rule (edge g86) :=
  labelled_rule g86 g3 g91 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @boundg3) (by exact @boundg91) (by decide) (by decide)

def g92 : Edges 11 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (9,7), (10,7)]

noncomputable def middle9grade : Fin 11 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g92) 19 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g92) middle9grade 19 9 11 {2}
    [(1,2,false,0), (0,1,true,0), (6,0,false,0), (7,6,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g92) (edge g3) middle9grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 11 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g93 : Edges 10 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,0)]

def g94 : Edges 7 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,0)]

theorem boundg94 : Universal (edge g94) 10 :=
  LeafCertificates.relabel g94 g57 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg57) (by decide)

theorem boundg93 : Universal (edge g93) 10 :=
  combine_pieces g93 g94 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @boundg94) (by exact @boundg7) (by decide) (by decide)

def g92p7 : Rule (edge g92) :=
  labelled_rule g92 g93 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg93) (by exact @boundg4) (by decide) (by decide)

def g92p1 : Rule (edge g92) :=
  labelled_rule g92 g4 g91 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg91) (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 19 :=
  ScoreSeed.by_scores ([g92p7, g92p1] : List (Rule (edge g92))).get 19 9 11 (by decide) middle9

def g86p6 : Rule (edge g86) :=
  labelled_rule g86 g4 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 19 (by exact @boundg4) (by exact @boundg92) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 20 :=
  ScoreSeed.by_scores ([g86p8, g86p1, g86p6] : List (Rule (edge g86))).get 20 9 11 (by decide) middle8

def g95 : Edges 11 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (8,7), (9,7), (10,7)]

def g96 : Edges 7 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1)]

def g97 : Edges 3 := [(1,0), (2,1)]

theorem boundg97 : Universal (edge g97) 3 :=
  LeafCertificates.relabel g97 g74 ([2, 1, 0]).get false (by decide) (by decide) (by exact @boundg74) (by decide)

def g96p2 : Rule (edge g96) :=
  labelled_rule g96 g97 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2]).get
    3 3 (by exact @boundg97) (by exact @boundg7) (by decide) (by decide)

def g98 : Edges 5 := [(1,2), (1,3), (1,4)]

theorem boundg98 : Universal (edge g98) 6 :=
  LeafCertificates.relabel g98 PortBatch.g446 ([0, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

def g96p1 : Rule (edge g96) :=
  labelled_rule g96 g3 g98 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 6 (by exact @boundg3) (by exact @boundg98) (by decide) (by decide)

theorem boundg96 : Universal (edge g96) 9 :=
  by_window ([g96p2, g96p1] : List (Rule (edge g96))).get 9 1 3 (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 13 :=
  combine_pieces g95 g96 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg96) (by exact @boundg15) (by decide) (by decide)

def site107Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site107Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site107 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-327287763" g81 12 true site107Leaves g86 0 7 site107Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=13) (by exact @boundg86)
    (RootSlack.without_certificate g86 7 g95 ([0, 1, 2, 3, 4, 5, 6, 0, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg95))

end SumnerLocal.ThreeArmBounds.Pivot.ForkSavingsGroup5
