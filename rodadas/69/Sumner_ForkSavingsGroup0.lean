import Sumner_ForkSavingsLabels
import Sumner_RootSlackLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkSavingsGroup0
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (12,11), (13,12), (14,12), (15,12)]

def g1 : Edges 12 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0)]

def g2 : Edges 0 := []

def g3 : Edges 2 := [(1,0)]

def g4 : Edges 8 := [(0,1), (0,2), (0,3), (0,4), (5,6), (5,7)]

theorem boundg2 : Universal (edge g2) 0 :=
  LeafCertificates.relabel g2 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

theorem boundg3 : Universal (edge g3) 2 :=
  LeafCertificates.relabel g3 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

theorem boundg4 : Universal (edge g4) 9 :=
  LeafCertificates.relabel g4 PortBatch.g704 ([1, 0, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg704) (by decide)

noncomputable def a0roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 8 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 2)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g1) :=
  PortOrder.labelled g1 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 9 0) (PortOrder.four 0 10 9 0)
    (PortOrder.forests g2 g3 g4 g2) (PortOrder.four_bounds g2 g3 g4 g2 (by exact @boundg2) (by exact @boundg3) (by exact @boundg4) (by exact @boundg2))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g3 g4 g2) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1))).get ([a0] : List (PortOrder.Rule (edge g1))).get 22 11 (by decide) (by decide) (by decide)

def g5 : Edges 11 := [(1,0), (1,2), (7,2), (7,8), (7,9), (10,0)]

def g6 : Edges 7 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0)]

def g7 : Edges 4 := []

def g8 : Edges 6 := [(2,1), (2,3), (2,4), (5,0)]

theorem boundg8 : Universal (edge g8) 6 :=
  LeafCertificates.relabel g8 PortPilot.g39 ([0, 2, 1, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

def g6p1 : Rule (edge g6) :=
  labelled_rule g6 g2 g8 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg2) (by exact @boundg8) (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 12 :=
  by_window ([g6p1] : List (Rule (edge g6))).get 12 0 6 (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 4 :=
  LeafCertificates.relabel g7 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg5 : Universal (edge g5) 12 :=
  combine_pieces g5 g6 g7 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 4 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def site000Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site000Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site000 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-013955701" g0 12 true site000Leaves g1 11 3 site000Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=12) (by exact @boundg1)
    (RootSlack.without_certificate g1 3 g5 ([0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg5))

def g9 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (13,12), (14,12), (15,12)]

def g10 : Edges 12 := [(0,8), (1,0), (1,2), (2,5), (2,6), (2,7), (3,2), (4,2), (8,9), (8,10), (8,11)]

def g11 : Edges 8 := [(0,4), (1,0), (4,5), (4,6), (4,7)]

def g12 : Edges 3 := []

def g13 : Edges 6 := [(0,2), (1,0), (2,3), (2,4), (2,5)]

def g14 : Edges 2 := []

theorem boundg13 : Universal (edge g13) 8 :=
  LeafCertificates.relabel g13 PortBatch.g119 ([0, 5, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

theorem boundg14 : Universal (edge g14) 2 :=
  LeafCertificates.relabel g14 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg11 : Universal (edge g11) 8 :=
  combine_pieces g11 g13 g14 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 3 :=
  LeafCertificates.relabel g12 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g10p2 : Rule (edge g10) :=
  labelled_rule g10 g11 g12 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 3 (by exact @boundg11) (by exact @boundg12) (by decide) (by decide)

def g15 : Edges 11 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10)]

def g15p2 : Rule (edge g15) :=
  labelled_rule g15 g11 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 2 (by exact @boundg11) (by exact @boundg14) (by decide) (by decide)

def g16 : Edges 10 := [(0,6), (1,0), (1,2), (2,5), (3,2), (4,2), (6,7), (6,8), (6,9)]

def g17 : Edges 1 := []

theorem boundg17 : Universal (edge g17) 1 :=
  LeafCertificates.relabel g17 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

def g16p2 : Rule (edge g16) :=
  labelled_rule g16 g11 g17 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg11) (by exact @boundg17) (by decide) (by decide)

def g18 : Edges 5 := [(0,1), (1,4), (2,1), (3,1)]

def g19 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg18 : Universal (edge g18) 7 :=
  LeafCertificates.relabel g18 PortPilot.g3 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

theorem boundg19 : Universal (edge g19) 6 :=
  LeafCertificates.relabel g19 PortPilot.g40 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g16p0 : Rule (edge g16) :=
  labelled_rule g16 g18 g19 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    7 6 (by exact @boundg18) (by exact @boundg19) (by decide) (by decide)

def g20 : Edges 9 := [(0,6), (1,0), (1,2), (2,5), (3,2), (4,2), (6,7), (6,8)]

noncomputable def middle0grade : Fin 9 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g20) 13 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g20) middle0grade 13 6 8 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (0,1,true,0), (6,0,true,0), (7,6,true,0), (8,6,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g20) (edge g17) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 8 (by exact @boundg17) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g21 : Edges 7 := [(0,4), (1,0), (4,5), (4,6)]

def g22 : Edges 5 := [(0,2), (1,0), (2,3), (2,4)]

theorem boundg22 : Universal (edge g22) 6 :=
  LeafCertificates.relabel g22 PortBatch.g245 ([0, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg21 : Universal (edge g21) 7 :=
  combine_pieces g21 g22 g14 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    6 2 (by exact @boundg22) (by exact @boundg14) (by decide) (by decide)

def g20p2 : Rule (edge g20) :=
  labelled_rule g20 g21 g17 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg21) (by exact @boundg17) (by decide) (by decide)

def g23 : Edges 8 := [(0,5), (1,4), (2,1), (3,1), (5,6), (5,7)]

theorem boundg23 : Universal (edge g23) 9 :=
  LeafCertificates.relabel g23 PortBatch.g443 ([5, 0, 6, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg443) (by decide)

def g20p1 : Rule (edge g20) :=
  labelled_rule g20 g2 g23 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg2) (by exact @boundg23) (by decide) (by decide)

def g24 : Edges 8 := [(0,5), (1,0), (1,2), (3,2), (4,2), (5,6), (5,7)]

def g24p2 : Rule (edge g24) :=
  labelled_rule g24 g21 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg21) (by exact @boundg2) (by decide) (by decide)

def g25 : Edges 4 := [(0,1), (2,1), (3,1)]

def g26 : Edges 3 := [(0,1), (0,2)]

theorem boundg25 : Universal (edge g25) 6 :=
  LeafCertificates.relabel g25 g19 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg19) (by decide)

theorem boundg26 : Universal (edge g26) 4 :=
  LeafCertificates.relabel g26 PortPilot.g36 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

def g24p0 : Rule (edge g24) :=
  labelled_rule g24 g25 g26 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    6 4 (by exact @boundg25) (by exact @boundg26) (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 12 :=
  by_window ([g24p2, g24p0] : List (Rule (edge g24))).get 12 6 0 (by decide) (by decide)

def g20p5 : Rule (edge g20) :=
  labelled_rule g20 g24 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7]).get
    12 0 (by exact @boundg24) (by exact @boundg2) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 13 :=
  ScoreSeed.by_scores ([g20p2, g20p1, g20p5] : List (Rule (edge g20))).get 13 6 8 (by decide) middle0

def g16p7 : Rule (edge g16) :=
  labelled_rule g16 g20 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8]).get
    13 0 (by exact @boundg20) (by exact @boundg2) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 14 :=
  by_window ([g16p2, g16p0, g16p7] : List (Rule (edge g16))).get 14 7 0 (by decide) (by decide)

def g15p5 : Rule (edge g15) :=
  labelled_rule g15 g16 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg16) (by exact @boundg2) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 16 :=
  by_window ([g15p2, g15p5] : List (Rule (edge g15))).get 16 8 0 (by decide) (by decide)

def g10p5 : Rule (edge g10) :=
  labelled_rule g10 g15 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg15) (by exact @boundg2) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 19 :=
  by_window ([g10p2, g10p5] : List (Rule (edge g10))).get 19 8 0 (by decide) (by decide)

def g27 : Edges 11 := [(0,7), (1,4), (1,5), (1,6), (2,1), (3,1), (7,8), (7,9), (7,10)]

theorem boundg27 : Universal (edge g27) 13 :=
  LeafCertificates.relabel g27 PortBatch.g485 ([0, 6, 5, 7, 8, 9, 10, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg485) (by decide)

def site001Leaves : Fin 3 ↪ Fin 16 := ⟨([9, 10, 11]).get,by decide⟩
def site001Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site001 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028354051" g9 8 false site001Leaves g10 0 1 site001Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=19) (C:=13) (by exact @boundg10)
    (RootSlack.without_certificate g10 1 g27 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg27))

def g28 : Edges 12 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11)]

def g29 : Edges 8 := [(0,1), (0,4), (4,5), (4,6), (4,7)]

def g30 : Edges 6 := [(0,1), (0,2), (2,3), (2,4), (2,5)]

def g31 : Edges 2 := [(0,1)]

theorem boundg31 : Universal (edge g31) 2 :=
  LeafCertificates.relabel g31 g3 ([1, 0]).get false (by decide) (by decide) (by exact @boundg3) (by decide)

def g30p2 : Rule (edge g30) :=
  labelled_rule g30 g31 g12 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    2 3 (by exact @boundg31) (by exact @boundg12) (by decide) (by decide)

def g32 : Edges 5 := [(1,2), (1,3), (1,4)]

theorem boundg32 : Universal (edge g32) 6 :=
  LeafCertificates.relabel g32 PortBatch.g446 ([0, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

def g30p0 : Rule (edge g30) :=
  labelled_rule g30 g2 g32 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 6 (by exact @boundg2) (by exact @boundg32) (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 8 :=
  by_window ([g30p2, g30p0] : List (Rule (edge g30))).get 8 0 3 (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 8 :=
  combine_pieces g29 g30 g14 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg30) (by exact @boundg14) (by decide) (by decide)

def g28p2 : Rule (edge g28) :=
  labelled_rule g28 g12 g29 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @boundg12) (by exact @boundg29) (by decide) (by decide)

def g33 : Edges 11 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1), (7,8), (7,9), (7,10)]

def g34 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1)]

def g34p1 : Rule (edge g34) :=
  labelled_rule g34 g12 g12 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    3 3 (by exact @boundg12) (by exact @boundg12) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 11 :=
  by_window ([g34p1] : List (Rule (edge g34))).get 11 3 3 (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 13 :=
  combine_pieces g33 g34 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg34) (by exact @boundg19) (by decide) (by decide)

def g28p0 : Rule (edge g28) :=
  labelled_rule g28 g2 g33 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg2) (by exact @boundg33) (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 16 :=
  by_window ([g28p2, g28p0] : List (Rule (edge g28))).get 16 0 8 (by decide) (by decide)

def g35 : Edges 11 := [(0,1), (0,7), (2,1), (2,3), (2,4), (5,2), (6,2), (7,8), (7,9), (7,10)]

noncomputable def middle1grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g35) 15 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g35) middle1grade 15 5 7 {7}
    [(0,7,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (5,2,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g35) (edge g17) middle1grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg17) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g35p2 : Rule (edge g35) :=
  labelled_rule g35 g14 g29 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 8 (by exact @boundg14) (by exact @boundg29) (by decide) (by decide)

def g36 : Edges 10 := [(0,6), (1,2), (1,3), (4,1), (5,1), (6,7), (6,8), (6,9)]

def g37 : Edges 5 := [(0,1), (1,2), (1,3), (1,4)]

def g38 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

theorem boundg37 : Universal (edge g37) 7 :=
  LeafCertificates.relabel g37 g18 ([4, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg18) (by decide)

theorem boundg38 : Universal (edge g38) 7 :=
  LeafCertificates.relabel g38 PortBatch.g90 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem boundg36 : Universal (edge g36) 12 :=
  combine_pieces g36 g37 g38 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 7 (by exact @boundg37) (by exact @boundg38) (by decide) (by decide)

def g35p1 : Rule (edge g35) :=
  labelled_rule g35 g36 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg36) (by exact @boundg2) (by decide) (by decide)

def g39 : Edges 10 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,7), (6,8), (6,9)]

def g40 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (5,1)]

theorem boundg40 : Universal (edge g40) 9 :=
  LeafCertificates.relabel g40 PortBatch.g379 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg39 : Universal (edge g39) 12 :=
  combine_pieces g39 g40 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg40) (by exact @boundg19) (by decide) (by decide)

def g35p0 : Rule (edge g35) :=
  labelled_rule g35 g2 g39 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg2) (by exact @boundg39) (by decide) (by decide)

def g41 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2)]

def g42 : Edges 4 := [(0,1)]

theorem boundg42 : Universal (edge g42) 4 :=
  LeafCertificates.relabel g42 PortPilot.g63 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg63) (by decide)

def g41p2 : Rule (edge g41) :=
  labelled_rule g41 g14 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg14) (by exact @boundg42) (by decide) (by decide)

def g43 : Edges 6 := [(0,1), (2,1), (2,3), (2,4), (5,2)]

theorem boundg43 : Universal (edge g43) 8 :=
  LeafCertificates.relabel g43 PortBatch.g394 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg394) (by decide)

def g41p5 : Rule (edge g41) :=
  labelled_rule g41 g2 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 8 (by exact @boundg2) (by exact @boundg43) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 10 :=
  by_window ([g41p2, g41p5] : List (Rule (edge g41))).get 10 0 4 (by decide) (by decide)

def g35p7 : Rule (edge g35) :=
  labelled_rule g35 g41 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    10 3 (by exact @boundg41) (by exact @boundg12) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 15 :=
  ScoreSeed.by_scores ([g35p2, g35p1, g35p0, g35p7] : List (Rule (edge g35))).get 15 5 7 (by decide) middle1

def site002Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site002Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site002 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028354051" g9 12 true site002Leaves g28 0 5 site002Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=16) (C:=15) (by exact @boundg28)
    (RootSlack.without_certificate g28 5 g35 ([0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg35))

def g44 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (13,12), (14,12), (15,12)]

def g45 : Edges 12 := [(0,8), (1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (3,2), (8,9), (8,10), (8,11)]

def g46 : Edges 7 := [(0,3), (1,0), (3,4), (3,5), (3,6)]

theorem boundg46 : Universal (edge g46) 8 :=
  LeafCertificates.relabel g46 PortBatch.g304 ([0, 5, 6, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

def g45p2 : Rule (edge g45) :=
  labelled_rule g45 g46 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 4 (by exact @boundg46) (by exact @boundg7) (by decide) (by decide)

def g47 : Edges 11 := [(0,8), (1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (3,2), (8,9), (8,10)]

def g48 : Edges 6 := [(0,3), (1,0), (3,4), (3,5)]

theorem boundg48 : Universal (edge g48) 6 :=
  LeafCertificates.relabel g48 PortBatch.g306 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

def g47p2 : Rule (edge g47) :=
  labelled_rule g47 g48 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5]).get
    6 4 (by exact @boundg48) (by exact @boundg7) (by decide) (by decide)

def g49 : Edges 8 := [(1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (3,2)]

def g50 : Edges 3 := [(1,0)]

theorem boundg50 : Universal (edge g50) 3 :=
  LeafCertificates.relabel g50 PortBatch.g117 ([2, 0, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

def g49p2 : Rule (edge g49) :=
  labelled_rule g49 g50 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg50) (by exact @boundg7) (by decide) (by decide)

def g51 : Edges 7 := [(1,3), (1,4), (1,5), (1,6), (2,1)]

theorem boundg51 : Universal (edge g51) 9 :=
  LeafCertificates.relabel g51 PortBatch.g504 ([6, 1, 2, 0, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg504) (by decide)

def g49p1 : Rule (edge g49) :=
  labelled_rule g49 g2 g51 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg2) (by exact @boundg51) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 12 :=
  by_window ([g49p2, g49p1] : List (Rule (edge g49))).get 12 0 4 (by decide) (by decide)

def g47p8 : Rule (edge g47) :=
  labelled_rule g47 g49 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    12 2 (by exact @boundg49) (by exact @boundg14) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 16 :=
  by_window ([g47p2, g47p8] : List (Rule (edge g47))).get 16 6 2 (by decide) (by decide)

def g45p9 : Rule (edge g45) :=
  labelled_rule g45 g47 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10]).get
    16 0 (by exact @boundg47) (by exact @boundg2) (by decide) (by decide)

def g45p8 : Rule (edge g45) :=
  labelled_rule g45 g49 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    12 3 (by exact @boundg49) (by exact @boundg12) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 19 :=
  by_window ([g45p2, g45p9, g45p8] : List (Rule (edge g45))).get 19 8 0 (by decide) (by decide)

def g52 : Edges 11 := [(0,7), (1,3), (1,4), (1,5), (1,6), (2,1), (7,8), (7,9), (7,10)]

def g53 : Edges 6 := [(0,2), (0,3), (0,4), (0,5), (1,0)]

theorem boundg53 : Universal (edge g53) 9 :=
  LeafCertificates.relabel g53 PortBatch.g290 ([1, 5, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

theorem boundg52 : Universal (edge g52) 13 :=
  combine_pieces g52 g53 g37 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 7 (by exact @boundg53) (by exact @boundg37) (by decide) (by decide)

def site003Leaves : Fin 3 ↪ Fin 16 := ⟨([9, 10, 11]).get,by decide⟩
def site003Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site003 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028354067" g44 8 false site003Leaves g45 0 1 site003Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=19) (C:=13) (by exact @boundg45)
    (RootSlack.without_certificate g45 1 g52 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg52))

def g54 : Edges 12 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11)]

def g55 : Edges 7 := [(0,1), (0,3), (3,4), (3,5), (3,6)]

theorem boundg55 : Universal (edge g55) 8 :=
  combine_pieces g55 g30 g17 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg30) (by exact @boundg17) (by decide) (by decide)

def g54p2 : Rule (edge g54) :=
  labelled_rule g54 g7 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @boundg7) (by exact @boundg55) (by decide) (by decide)

def g56 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,8), (7,9), (7,10)]

def g57 : Edges 7 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1)]

def g57p1 : Rule (edge g57) :=
  labelled_rule g57 g7 g14 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg7) (by exact @boundg14) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 11 :=
  by_window ([g57p1] : List (Rule (edge g57))).get 11 4 2 (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 13 :=
  combine_pieces g56 g57 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg57) (by exact @boundg19) (by decide) (by decide)

def g54p0 : Rule (edge g54) :=
  labelled_rule g54 g2 g56 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg2) (by exact @boundg56) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 17 :=
  by_window ([g54p2, g54p0] : List (Rule (edge g54))).get 17 0 8 (by decide) (by decide)

def g58 : Edges 11 := [(0,1), (0,7), (2,1), (2,3), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10)]

def g58p2 : Rule (edge g58) :=
  labelled_rule g58 g12 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 8 (by exact @boundg12) (by exact @boundg55) (by decide) (by decide)

def g59 : Edges 10 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,7), (6,8), (6,9)]

def g60 : Edges 6 := [(1,0), (1,2), (3,1), (4,1), (5,1)]

theorem boundg60 : Universal (edge g60) 9 :=
  LeafCertificates.relabel g60 g40 ([4, 1, 5, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg40) (by decide)

theorem boundg59 : Universal (edge g59) 12 :=
  combine_pieces g59 g60 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg60) (by exact @boundg19) (by decide) (by decide)

def g58p0 : Rule (edge g58) :=
  labelled_rule g58 g2 g59 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg2) (by exact @boundg59) (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 16 :=
  by_window ([g58p2, g58p0] : List (Rule (edge g58))).get 16 0 8 (by decide) (by decide)

def site004Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site004Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site004 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028354067" g44 12 true site004Leaves g54 0 4 site004Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=17) (C:=16) (by exact @boundg54)
    (RootSlack.without_certificate g54 4 g58 ([0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg58))

def g61 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (13,12), (14,12), (15,12)]

def g62 : Edges 12 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8)]

def g63 : Edges 12 := [(1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (3,2), (8,0), (8,9), (8,10), (8,11)]

noncomputable def middle2grade : Fin 12 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g63) 18 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g63) middle2grade 18 8 11 {2}
    [(1,2,false,0), (4,2,true,0), (3,2,false,0), (0,1,true,0), (8,0,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (5,2,true,0), (6,2,true,0), (7,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g63) (edge g17) middle2grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 11 (by exact @boundg17) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g64 : Edges 11 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2)]

def g65 : Edges 8 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2)]

theorem boundg65 : Universal (edge g65) 12 :=
  LeafCertificates.relabel g65 g49 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg49) (by decide)

theorem boundg64 : Universal (edge g64) 12 :=
  combine_pieces g64 g65 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    12 3 (by exact @boundg65) (by exact @boundg12) (by decide) (by decide)

def g62p8 : Rule (edge g62) :=
  labelled_rule g62 g64 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg64) (by exact @boundg2) (by decide) (by decide)

def g66 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (8,7), (9,7), (10,7)]

def g67 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg67 : Universal (edge g67) 6 :=
  LeafCertificates.relabel g67 g25 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg25) (by decide)

theorem boundg66 : Universal (edge g66) 13 :=
  combine_pieces g66 g57 g67 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg57) (by exact @boundg67) (by decide) (by decide)

def g62p0 : Rule (edge g62) :=
  labelled_rule g62 g2 g66 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg2) (by exact @boundg66) (by decide) (by decide)

def g68 : Edges 7 := [(0,1), (0,3), (4,3), (5,3), (6,3)]

def g69 : Edges 6 := [(0,1), (0,2), (3,2), (4,2), (5,2)]

theorem boundg69 : Universal (edge g69) 10 :=
  LeafCertificates.relabel g69 PortBatch.g546 ([0, 5, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg546) (by decide)

theorem boundg68 : Universal (edge g68) 10 :=
  combine_pieces g68 g69 g17 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 1 (by exact @boundg69) (by exact @boundg17) (by decide) (by decide)

def g62p2 : Rule (edge g62) :=
  labelled_rule g62 g7 g68 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 10 (by exact @boundg7) (by exact @boundg68) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 18 :=
  ScoreSeed.by_scores ([g62p8, g62p0, g62p2] : List (Rule (edge g62))).get 18 6 9 (by decide) (PortOrder.turn_middle (D:=edge g62) (E:=edge g63) (by decide) middle2 (by decide))

def g70 : Edges 11 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8)]

def g71 : Edges 10 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (8,7), (9,7)]

def g72 : Edges 3 := [(1,0), (2,0)]

theorem boundg72 : Universal (edge g72) 4 :=
  LeafCertificates.relabel g72 g26 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg26) (by decide)

theorem boundg71 : Universal (edge g71) 11 :=
  combine_pieces g71 g57 g72 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    11 4 (by exact @boundg57) (by exact @boundg72) (by decide) (by decide)

def g70p0 : Rule (edge g70) :=
  labelled_rule g70 g2 g71 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg2) (by exact @boundg71) (by decide) (by decide)

def g73 : Edges 6 := [(0,1), (0,3), (4,3), (5,3)]

def g74 : Edges 5 := [(0,1), (0,2), (3,2), (4,2)]

theorem boundg74 : Universal (edge g74) 8 :=
  LeafCertificates.relabel g74 PortBatch.g33 ([2, 3, 1, 0, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

theorem boundg73 : Universal (edge g73) 8 :=
  combine_pieces g73 g74 g17 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4]).get
    8 1 (by exact @boundg74) (by exact @boundg17) (by decide) (by decide)

def g70p2 : Rule (edge g70) :=
  labelled_rule g70 g7 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @boundg7) (by exact @boundg73) (by decide) (by decide)

theorem boundg70 : Universal (edge g70) 16 :=
  by_window ([g70p0, g70p2] : List (Rule (edge g70))).get 16 0 8 (by decide) (by decide)

def site005Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site005Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site005 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028354079" g61 12 true site005Leaves g62 0 9 site005Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=18) (C:=16) (by exact @boundg62)
    (RootSlack.without_certificate g62 9 g70 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 9, 10]).get
      (by decide) (by decide) (by exact @boundg70))

def g75 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (13,12), (14,12), (15,12)]

def g76 : Edges 12 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (8,11)]

def g77 : Edges 5 := []

theorem boundg77 : Universal (edge g77) 5 :=
  linear g77 ([0, 1, 2, 3, 4]).get (by decide) (by decide)

def g76p2 : Rule (edge g76) :=
  labelled_rule g76 g13 g77 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @boundg13) (by exact @boundg77) (by decide) (by decide)

def g78 : Edges 11 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10)]

def g78p2 : Rule (edge g78) :=
  labelled_rule g78 g22 g77 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4]).get
    6 5 (by exact @boundg22) (by exact @boundg77) (by decide) (by decide)

def g79 : Edges 8 := [(1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7)]

def g79p2 : Rule (edge g79) :=
  labelled_rule g79 g3 g77 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @boundg3) (by exact @boundg77) (by decide) (by decide)

def g80 : Edges 7 := [(1,2), (1,3), (1,4), (1,5), (1,6)]

def g81 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (0,5)]

def g81p0 : Rule (edge g81) :=
  labelled_rule g81 g2 g77 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg2) (by exact @boundg77) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 10 :=
  by_window ([g81p0] : List (Rule (edge g81))).get 10 0 5 (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 10 :=
  combine_pieces g80 g81 g17 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 1 (by exact @boundg81) (by exact @boundg17) (by decide) (by decide)

def g79p1 : Rule (edge g79) :=
  labelled_rule g79 g2 g80 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg2) (by exact @boundg80) (by decide) (by decide)

theorem boundg79 : Universal (edge g79) 12 :=
  by_window ([g79p2, g79p1] : List (Rule (edge g79))).get 12 0 5 (by decide) (by decide)

def g78p8 : Rule (edge g78) :=
  labelled_rule g78 g79 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    12 2 (by exact @boundg79) (by exact @boundg14) (by decide) (by decide)

def g82 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6)]

def g82p1 : Rule (edge g82) :=
  labelled_rule g82 g17 g77 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg17) (by exact @boundg77) (by decide) (by decide)

theorem boundg82 : Universal (edge g82) 11 :=
  by_window ([g82p1] : List (Rule (edge g82))).get 11 1 5 (by decide) (by decide)

def g78p0 : Rule (edge g78) :=
  labelled_rule g78 g82 g26 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    11 4 (by exact @boundg82) (by exact @boundg26) (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 16 :=
  by_window ([g78p2, g78p8, g78p0] : List (Rule (edge g78))).get 16 6 2 (by decide) (by decide)

def g76p9 : Rule (edge g76) :=
  labelled_rule g76 g78 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10]).get
    16 0 (by exact @boundg78) (by exact @boundg2) (by decide) (by decide)

def g76p8 : Rule (edge g76) :=
  labelled_rule g76 g79 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    12 3 (by exact @boundg79) (by exact @boundg12) (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 19 :=
  by_window ([g76p2, g76p9, g76p8] : List (Rule (edge g76))).get 19 8 0 (by decide) (by decide)

def g83 : Edges 11 := [(0,7), (1,2), (1,3), (1,4), (1,5), (1,6), (7,8), (7,9), (7,10)]

theorem boundg83 : Universal (edge g83) 13 :=
  combine_pieces g83 g81 g37 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1, .inr 2, .inr 3, .inr 4]).get
    10 7 (by exact @boundg81) (by exact @boundg37) (by decide) (by decide)

def site006Leaves : Fin 3 ↪ Fin 16 := ⟨([9, 10, 11]).get,by decide⟩
def site006Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site006 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028354083" g75 8 false site006Leaves g76 0 1 site006Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=19) (C:=13) (by exact @boundg76)
    (RootSlack.without_certificate g76 1 g83 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg83))

def g84 : Edges 12 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11)]

def g85 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (7,8), (7,9), (7,10)]

def g86 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1)]

theorem boundg86 : Universal (edge g86) 11 :=
  LeafCertificates.relabel g86 g82 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg82) (by decide)

theorem boundg85 : Universal (edge g85) 13 :=
  combine_pieces g85 g86 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg86) (by exact @boundg19) (by decide) (by decide)

def g84p0 : Rule (edge g84) :=
  labelled_rule g84 g2 g85 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg2) (by exact @boundg85) (by decide) (by decide)

def g84p2 : Rule (edge g84) :=
  labelled_rule g84 g77 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 8 (by exact @boundg77) (by exact @boundg30) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 18 :=
  by_window ([g84p0, g84p2] : List (Rule (edge g84))).get 18 0 8 (by decide) (by decide)

def g87 : Edges 11 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10)]

def g88 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7), (6,8), (6,9)]

def g89 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

theorem boundg89 : Universal (edge g89) 9 :=
  LeafCertificates.relabel g89 g53 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg53) (by decide)

theorem boundg88 : Universal (edge g88) 12 :=
  combine_pieces g88 g89 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg89) (by exact @boundg19) (by decide) (by decide)

def g87p0 : Rule (edge g87) :=
  labelled_rule g87 g2 g88 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg2) (by exact @boundg88) (by decide) (by decide)

def g87p2 : Rule (edge g87) :=
  labelled_rule g87 g7 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @boundg7) (by exact @boundg30) (by decide) (by decide)

theorem boundg87 : Universal (edge g87) 16 :=
  by_window ([g87p0, g87p2] : List (Rule (edge g87))).get 16 0 8 (by decide) (by decide)

def site007Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site007Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site007 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028354083" g75 12 true site007Leaves g84 0 3 site007Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=18) (C:=16) (by exact @boundg84)
    (RootSlack.without_certificate g84 3 g87 ([0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg87))

def g90 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (13,12), (14,12), (15,12)]

def g91 : Edges 12 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8)]

def g92 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (8,7), (9,7), (10,7)]

theorem boundg92 : Universal (edge g92) 13 :=
  combine_pieces g92 g86 g67 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg86) (by exact @boundg67) (by decide) (by decide)

def g91p0 : Rule (edge g91) :=
  labelled_rule g91 g2 g92 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg2) (by exact @boundg92) (by decide) (by decide)

def g91p2 : Rule (edge g91) :=
  labelled_rule g91 g77 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 10 (by exact @boundg77) (by exact @boundg69) (by decide) (by decide)

theorem boundg91 : Universal (edge g91) 20 :=
  by_window ([g91p0, g91p2] : List (Rule (edge g91))).get 20 0 10 (by decide) (by decide)

def g93 : Edges 11 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8)]

def g94 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (8,7), (9,7)]

theorem boundg94 : Universal (edge g94) 11 :=
  combine_pieces g94 g86 g72 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    11 4 (by exact @boundg86) (by exact @boundg72) (by decide) (by decide)

def g93p0 : Rule (edge g93) :=
  labelled_rule g93 g2 g94 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg2) (by exact @boundg94) (by decide) (by decide)

def g93p2 : Rule (edge g93) :=
  labelled_rule g93 g77 g74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 8 (by exact @boundg77) (by exact @boundg74) (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 16 :=
  by_window ([g93p0, g93p2] : List (Rule (edge g93))).get 16 0 8 (by decide) (by decide)

def site008Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site008Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site008 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028354095" g90 12 true site008Leaves g91 0 9 site008Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=16) (by exact @boundg91)
    (RootSlack.without_certificate g91 9 g93 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 9, 10]).get
      (by decide) (by decide) (by exact @boundg93))

def g95 : Edges 16 := [(0,1), (0,14), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (10,1), (11,10), (12,10), (13,10), (15,14)]

def g96 : Edges 12 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (11,10)]

def g97 : Edges 8 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7)]

theorem boundg97 : Universal (edge g97) 10 :=
  LeafCertificates.relabel g97 PortBatch.g541 ([1, 0, 2, 3, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg541) (by decide)

noncomputable def a1roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 8 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g96) :=
  PortOrder.labelled g96 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g2 g3 g97 g2) (PortOrder.four_bounds g2 g3 g97 g2 (by exact @boundg2) (by exact @boundg3) (by exact @boundg97) (by exact @boundg2))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g96.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g3 g97 g2) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg96 : Universal (edge g96) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g96))).get ([a1] : List (PortOrder.Rule (edge g96))).get 22 11 (by decide) (by decide) (by decide)

def g98 : Edges 11 := [(0,1), (0,9), (5,1), (5,6), (5,7), (5,8), (10,9)]

def g99 : Edges 8 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6)]

theorem boundg99 : Universal (edge g99) 14 :=
  LeafCertificates.relabel g99 PortBatch.g668 ([1, 0, 4, 5, 6, 7, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg668) (by decide)

theorem boundg98 : Universal (edge g98) 14 :=
  combine_pieces g98 g99 g12 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 3 (by exact @boundg99) (by exact @boundg12) (by decide) (by decide)

def site009Leaves : Fin 3 ↪ Fin 16 := ⟨([11, 12, 13]).get,by decide⟩
def site009Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 10), .inl (some 11)]).get,by decide⟩

def site009 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028560317" g95 10 true site009Leaves g96 1 2 site009Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=14) (by exact @boundg96)
    (RootSlack.without_certificate g96 2 g98 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg98))

def g100 : Edges 16 := [(0,1), (0,14), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,1), (11,10), (12,10), (13,10), (15,14)]

def g101 : Edges 12 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (11,10)]

def g102 : Edges 12 := [(1,0), (1,2), (1,6), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (10,0), (10,11)]

noncomputable def middle3grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g102) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g102) middle3grade 20 9 11 {6}
    [(1,6,false,0), (7,6,true,0), (0,1,true,0), (2,1,true,0), (10,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (11,10,true,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g102) (edge g17) middle3grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg17) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g103 : Edges 11 := [(0,1), (0,9), (5,1), (6,5), (7,5), (8,5), (10,9)]

def g104 : Edges 8 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6)]

def g105 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (6,5)]

theorem boundg105 : Universal (edge g105) 7 :=
  LeafCertificates.relabel g105 PortPilot.g9 ([5, 1, 2, 3, 4, 6, 0]).get true (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

def g104p0 : Rule (edge g104) :=
  labelled_rule g104 g2 g105 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg2) (by exact @boundg105) (by decide) (by decide)

def g106 : Edges 4 := [(0,1), (0,2), (3,2)]

theorem boundg106 : Universal (edge g106) 4 :=
  LeafCertificates.relabel g106 PortBatch.g8 ([1, 2, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g104p2 : Rule (edge g104) :=
  labelled_rule g104 g12 g106 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg12) (by exact @boundg106) (by decide) (by decide)

theorem boundg104 : Universal (edge g104) 10 :=
  by_window ([g104p0, g104p2] : List (Rule (edge g104))).get 10 0 4 (by decide) (by decide)

theorem boundg103 : Universal (edge g103) 11 :=
  combine_pieces g103 g104 g12 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg104) (by exact @boundg12) (by decide) (by decide)

def g101p2 : Rule (edge g101) :=
  labelled_rule g101 g2 g103 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg2) (by exact @boundg103) (by decide) (by decide)

def g107 : Edges 11 := [(0,9), (1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (10,9)]

def g108 : Edges 7 := [(0,5), (2,1), (3,1), (4,1), (6,5)]

theorem boundg108 : Universal (edge g108) 8 :=
  LeafCertificates.relabel g108 PortBatch.g655 ([5, 0, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg107 : Universal (edge g107) 12 :=
  combine_pieces g107 g19 g108 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg19) (by exact @boundg108) (by decide) (by decide)

def g101p1 : Rule (edge g101) :=
  labelled_rule g101 g107 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg107) (by exact @boundg2) (by decide) (by decide)

theorem boundg101 : Universal (edge g101) 20 :=
  ScoreSeed.by_scores ([g101p2, g101p1] : List (Rule (edge g101))).get 20 8 10 (by decide) (PortOrder.turn_middle (D:=edge g101) (E:=edge g102) (by decide) middle3 (by decide))

def site010Leaves : Fin 3 ↪ Fin 16 := ⟨([7, 8, 9]).get,by decide⟩
def site010Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site010 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028560323" g100 6 true site010Leaves g101 1 2 site010Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=11) (by exact @boundg101)
    (RootSlack.without_certificate g101 2 g103 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg103))

def site011Leaves : Fin 3 ↪ Fin 16 := ⟨([11, 12, 13]).get,by decide⟩
def site011Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 10), .inl (some 11)]).get,by decide⟩

def site011 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028560323" g100 10 true site011Leaves g101 1 2 site011Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=11) (by exact @boundg101)
    (RootSlack.without_certificate g101 2 g103 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg103))

def g109 : Edges 16 := [(0,1), (0,14), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6), (10,1), (11,10), (12,10), (13,10), (15,14)]

def g110 : Edges 12 := [(0,1), (0,10), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6), (11,10)]

def g110p2 : Rule (edge g110) :=
  labelled_rule g110 g12 g104 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @boundg12) (by exact @boundg104) (by decide) (by decide)

def g111 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (10,9)]

def g112 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5)]

def g113 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg113 : Universal (edge g113) 7 :=
  LeafCertificates.relabel g113 g37 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg37) (by decide)

def g112p1 : Rule (edge g112) :=
  labelled_rule g112 g12 g113 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 7 (by exact @boundg12) (by exact @boundg113) (by decide) (by decide)

def g114 : Edges 8 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,4), (7,4)]

theorem boundg114 : Universal (edge g114) 11 :=
  LeafCertificates.relabel g114 PortBatch.g775 ([0, 5, 6, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg775) (by decide)

def g112p2 : Rule (edge g112) :=
  labelled_rule g112 g2 g114 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg2) (by exact @boundg114) (by decide) (by decide)

theorem boundg112 : Universal (edge g112) 14 :=
  by_window ([g112p1, g112p2] : List (Rule (edge g112))).get 14 0 7 (by decide) (by decide)

theorem boundg111 : Universal (edge g111) 14 :=
  combine_pieces g111 g112 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    14 2 (by exact @boundg112) (by exact @boundg3) (by decide) (by decide)

def g110p0 : Rule (edge g110) :=
  labelled_rule g110 g2 g111 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg2) (by exact @boundg111) (by decide) (by decide)

theorem boundg110 : Universal (edge g110) 20 :=
  by_window ([g110p2, g110p0] : List (Rule (edge g110))).get 20 0 10 (by decide) (by decide)

def site012Leaves : Fin 3 ↪ Fin 16 := ⟨([3, 4, 5]).get,by decide⟩
def site012Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site012 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028560334" g109 2 true site012Leaves g110 1 0 site012Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=14) (by exact @boundg110)
    (RootSlack.without_certificate g110 0 g111 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg111))

def site013Leaves : Fin 3 ↪ Fin 16 := ⟨([7, 8, 9]).get,by decide⟩
def site013Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site013 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028560334" g109 6 true site013Leaves g110 1 0 site013Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=14) (by exact @boundg110)
    (RootSlack.without_certificate g110 0 g111 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg111))

def site014Leaves : Fin 3 ↪ Fin 16 := ⟨([11, 12, 13]).get,by decide⟩
def site014Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 10), .inl (some 11)]).get,by decide⟩

def site014 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028560334" g109 10 true site014Leaves g110 1 0 site014Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=14) (by exact @boundg110)
    (RootSlack.without_certificate g110 0 g111 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg111))

def g115 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (10,1), (11,10), (12,10), (13,10), (14,0), (14,15)]

def g116 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (10,0), (10,11)]

def g117 : Edges 7 := [(1,2), (1,3), (1,4), (5,0), (5,6)]

theorem boundg117 : Universal (edge g117) 8 :=
  LeafCertificates.relabel g117 g108 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg108) (by decide)

noncomputable def a2roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 7 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 7)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g116) :=
  PortOrder.labelled g116 (PortOrder.four 0 3 7 0) (PortOrder.four 0 3 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests g2 g12 g117 g2) (PortOrder.four_bounds g2 g12 g117 g2 (by exact @boundg2) (by exact @boundg12) (by exact @boundg117) (by exact @boundg2))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g116.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g12 g117 g2) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg116 : Universal (edge g116) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g116))).get ([a2] : List (PortOrder.Rule (edge g116))).get 22 11 (by decide) (by decide) (by decide)

def g118 : Edges 11 := [(0,1), (5,1), (5,6), (5,7), (5,8), (9,0), (9,10)]

def g119 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0), (6,7)]

theorem boundg119 : Universal (edge g119) 14 :=
  LeafCertificates.relabel g119 PortBatch.g674 ([1, 0, 4, 5, 6, 7, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg674) (by decide)

theorem boundg118 : Universal (edge g118) 14 :=
  combine_pieces g118 g119 g12 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 3 (by exact @boundg119) (by exact @boundg12) (by decide) (by decide)

def site015Leaves : Fin 3 ↪ Fin 16 := ⟨([11, 12, 13]).get,by decide⟩
def site015Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 10), .inl (some 11)]).get,by decide⟩

def site015 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028560456" g115 10 true site015Leaves g116 1 2 site015Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=14) (by exact @boundg116)
    (RootSlack.without_certificate g116 2 g118 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg118))

def g120 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,1), (11,10), (12,10), (13,10), (14,0), (14,15)]

def g121 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,0), (10,11)]

def g122 : Edges 12 := [(0,10), (1,0), (1,2), (1,6), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (11,10)]

noncomputable def middle4grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g122) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g122) middle4grade 20 9 11 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (10,0,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (11,10,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g122) (edge g17) middle4grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg17) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g123 : Edges 11 := [(0,1), (5,1), (6,5), (7,5), (8,5), (9,0), (9,10)]

def g124 : Edges 8 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7)]

def g125 : Edges 4 := [(0,1), (2,0), (2,3)]

theorem boundg125 : Universal (edge g125) 4 :=
  LeafCertificates.relabel g125 PortPilot.g29 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g124p2 : Rule (edge g124) :=
  labelled_rule g124 g12 g125 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg12) (by exact @boundg125) (by decide) (by decide)

def g126 : Edges 7 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6)]

def g126p2 : Rule (edge g126) :=
  labelled_rule g126 g14 g125 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3)]).get
    2 4 (by exact @boundg14) (by exact @boundg125) (by decide) (by decide)

def g127 : Edges 6 := [(0,1), (2,1), (3,2), (4,0), (4,5)]

def g128 : Edges 3 := [(1,0), (2,1)]

theorem boundg128 : Universal (edge g128) 3 :=
  LeafCertificates.relabel g128 PortPilot.g22 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g127p0 : Rule (edge g127) :=
  labelled_rule g127 g31 g128 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg31) (by exact @boundg128) (by decide) (by decide)

def g127p2 : Rule (edge g127) :=
  labelled_rule g127 g17 g125 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg17) (by exact @boundg125) (by decide) (by decide)

def g129 : Edges 5 := [(0,1), (2,1), (3,0), (3,4)]

theorem boundg129 : Universal (edge g129) 5 :=
  PortSmall.certified g129 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 4, 2, 3]).get, ([0, 2, 1, 3, 4]).get, ([2, 3, 0, 1, 4]).get, ([2, 0, 3, 1, 4]).get, ([0, 3, 2, 4, 1]).get, ([1, 2, 0, 3, 4]).get, ([1, 3, 2, 0, 4]).get] (by decide) (by decide) (by decide)

def g127p3 : Rule (edge g127) :=
  labelled_rule g127 g2 g129 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg2) (by exact @boundg129) (by decide) (by decide)

theorem boundg127 : Universal (edge g127) 6 :=
  by_window ([g127p0, g127p2, g127p3] : List (Rule (edge g127))).get 6 0 3 (by decide) (by decide)

def g126p3 : Rule (edge g126) :=
  labelled_rule g126 g2 g127 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg2) (by exact @boundg127) (by decide) (by decide)

theorem boundg126 : Universal (edge g126) 8 :=
  by_window ([g126p2, g126p3] : List (Rule (edge g126))).get 8 0 4 (by decide) (by decide)

def g124p3 : Rule (edge g124) :=
  labelled_rule g124 g2 g126 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg2) (by exact @boundg126) (by decide) (by decide)

def g124p0 : Rule (edge g124) :=
  labelled_rule g124 g31 g113 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 7 (by exact @boundg31) (by exact @boundg113) (by decide) (by decide)

theorem boundg124 : Universal (edge g124) 10 :=
  by_window ([g124p2, g124p3, g124p0] : List (Rule (edge g124))).get 10 0 4 (by decide) (by decide)

theorem boundg123 : Universal (edge g123) 11 :=
  combine_pieces g123 g124 g12 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg124) (by exact @boundg12) (by decide) (by decide)

def g121p2 : Rule (edge g121) :=
  labelled_rule g121 g2 g123 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg2) (by exact @boundg123) (by decide) (by decide)

def g130 : Edges 11 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (9,0), (9,10)]

theorem boundg130 : Universal (edge g130) 12 :=
  LeafCertificates.relabel g130 g107 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10]).get true (by decide) (by decide) (by exact @boundg107) (by decide)

def g121p1 : Rule (edge g121) :=
  labelled_rule g121 g130 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg130) (by exact @boundg2) (by decide) (by decide)

theorem boundg121 : Universal (edge g121) 20 :=
  ScoreSeed.by_scores ([g121p2, g121p1] : List (Rule (edge g121))).get 20 8 10 (by decide) (PortOrder.turn_middle (D:=edge g121) (E:=edge g122) (by decide) middle4 (by decide))

def site016Leaves : Fin 3 ↪ Fin 16 := ⟨([7, 8, 9]).get,by decide⟩
def site016Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site016 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028560468" g120 6 true site016Leaves g121 1 2 site016Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=11) (by exact @boundg121)
    (RootSlack.without_certificate g121 2 g123 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg123))

def site017Leaves : Fin 3 ↪ Fin 16 := ⟨([11, 12, 13]).get,by decide⟩
def site017Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 10), .inl (some 11)]).get,by decide⟩

def site017 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028560468" g120 10 true site017Leaves g121 1 2 site017Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=11) (by exact @boundg121)
    (RootSlack.without_certificate g121 2 g123 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg123))

end SumnerLocal.ThreeArmBounds.Pivot.ForkSavingsGroup0
