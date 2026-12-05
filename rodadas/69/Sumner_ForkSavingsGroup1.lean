import Sumner_ForkSavingsLabels
import Sumner_RootSlackLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkSavingsGroup1
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,13), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,1), (10,11), (10,12), (14,13), (15,13)]

def g1 : Edges 12 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (10,9), (11,9)]

def g2 : Edges 0 := []

def g3 : Edges 3 := []

def g4 : Edges 7 := [(0,4), (1,2), (1,3), (5,4), (6,4)]

theorem boundg2 : Universal (edge g2) 0 :=
  LeafCertificates.relabel g2 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

theorem boundg3 : Universal (edge g3) 3 :=
  LeafCertificates.relabel g3 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg4 : Universal (edge g4) 8 :=
  LeafCertificates.relabel g4 PortBatch.g652 ([0, 4, 5, 6, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

noncomputable def a0roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 7 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 7)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g1) :=
  PortOrder.labelled g1 (PortOrder.four 0 3 7 0) (PortOrder.four 0 3 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests g2 g3 g4 g2) (PortOrder.four_bounds g2 g3 g4 g2 (by exact @boundg2) (by exact @boundg3) (by exact @boundg4) (by exact @boundg2))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g3 g4 g2) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1))).get ([a0] : List (PortOrder.Rule (edge g1))).get 22 11 (by decide) (by decide) (by decide)

def g5 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (9,8), (10,8)]

theorem boundg5 : Universal (edge g5) 14 :=
  LeafCertificates.relabel g5 PortBatch.g700 ([5, 6, 7, 8, 9, 0, 1, 10, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg700) (by decide)

def site018Leaves : Fin 3 ↪ Fin 16 := ⟨([7, 8, 9]).get,by decide⟩
def site018Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site018 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028564424" g0 6 true site018Leaves g1 1 0 site018Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=14) (by exact @boundg1)
    (RootSlack.without_certificate g1 0 g5 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg5))

def g6 : Edges 16 := [(0,1), (0,13), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,1), (11,10), (12,10), (14,13), (15,13)]

def g7 : Edges 12 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (10,9), (11,9)]

def g8 : Edges 12 := [(1,0), (1,2), (1,6), (3,2), (4,2), (5,2), (6,7), (6,8), (9,0), (9,10), (9,11)]

def g9 : Edges 1 := []

theorem boundg9 : Universal (edge g9) 1 :=
  LeafCertificates.relabel g9 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g8) 21 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g8) middle0grade 21 8 11 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (9,0,false,0), (3,2,false,0), (4,2,false,0), (10,9,true,0), (11,9,true,0), (5,2,false,0), (7,6,true,0), (8,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g8) (edge g9) middle0grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg9) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g10 : Edges 11 := [(0,8), (1,2), (1,3), (1,4), (6,5), (7,5), (9,8), (10,8)]

def g11 : Edges 4 := [(0,1), (2,1), (3,1)]

def g12 : Edges 7 := [(0,1), (0,2), (0,3), (5,4), (6,4)]

theorem boundg11 : Universal (edge g11) 6 :=
  LeafCertificates.relabel g11 PortPilot.g40 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg12 : Universal (edge g12) 8 :=
  LeafCertificates.relabel g12 g4 ([4, 0, 5, 6, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg4) (by decide)

theorem boundg10 : Universal (edge g10) 12 :=
  combine_pieces g10 g11 g12 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @boundg11) (by exact @boundg12) (by decide) (by decide)

def g7p1 : Rule (edge g7) :=
  labelled_rule g7 g10 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg10) (by exact @boundg2) (by decide) (by decide)

def g13 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (9,8), (10,8)]

def g14 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5)]

def g15 : Edges 3 := [(1,0), (2,0)]

noncomputable def middle1grade : Fin 8 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g14) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g14) middle1grade 13 5 6 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,0,false,0), (6,5,false,0), (7,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g14) (edge g9) middle1grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg9) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g16 : Edges 7 := [(4,0), (5,4), (6,4)]

theorem boundg16 : Universal (edge g16) 7 :=
  LeafCertificates.relabel g16 PortBatch.g319 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg319) (by decide)

def g14p1 : Rule (edge g14) :=
  labelled_rule g14 g2 g16 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg2) (by exact @boundg16) (by decide) (by decide)

def g14p0 : Rule (edge g14) :=
  labelled_rule g14 g12 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg12) (by exact @boundg2) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 13 :=
  ScoreSeed.by_scores ([g14p1, g14p0] : List (Rule (edge g14))).get 13 5 6 (by decide) middle1

theorem boundg15 : Universal (edge g15) 4 :=
  LeafCertificates.relabel g15 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg13 : Universal (edge g13) 13 :=
  combine_pieces g13 g14 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    13 4 (by exact @boundg14) (by exact @boundg15) (by decide) (by decide)

def g7p0 : Rule (edge g7) :=
  labelled_rule g7 g2 g13 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg2) (by exact @boundg13) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 21 :=
  ScoreSeed.by_scores ([g7p1, g7p0] : List (Rule (edge g7))).get 21 9 12 (by decide) (PortOrder.turn_middle (D:=edge g7) (E:=edge g8) (by decide) middle0 (by decide))

def site019Leaves : Fin 3 ↪ Fin 16 := ⟨([7, 8, 9]).get,by decide⟩
def site019Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site019 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028564429" g6 6 true site019Leaves g7 1 0 site019Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=21) (C:=13) (by exact @boundg7)
    (RootSlack.without_certificate g7 0 g13 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg13))

def g17 : Edges 16 := [(0,1), (0,13), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6), (10,1), (10,11), (10,12), (14,13), (15,13)]

def g18 : Edges 12 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (10,9), (11,9)]

def g19 : Edges 12 := [(1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (7,6), (8,6), (9,0), (9,10), (9,11)]

noncomputable def middle2grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g19) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g19) middle2grade 20 8 11 {2}
    [(1,2,false,0), (0,1,true,0), (6,1,true,0), (9,0,false,0), (7,6,false,0), (8,6,false,0), (10,9,true,0), (11,9,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g19) (edge g9) middle2grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg9) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g20 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (9,8), (10,8)]

def g21 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

def g22 : Edges 7 := [(1,0), (2,1), (3,1), (4,1)]

def g23 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

def g24 : Edges 2 := []

theorem boundg23 : Universal (edge g23) 7 :=
  LeafCertificates.relabel g23 PortPilot.g3 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

theorem boundg24 : Universal (edge g24) 2 :=
  LeafCertificates.relabel g24 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg22 : Universal (edge g22) 7 :=
  combine_pieces g22 g23 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    7 2 (by exact @boundg23) (by exact @boundg24) (by decide) (by decide)

def g21p5 : Rule (edge g21) :=
  labelled_rule g21 g2 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg2) (by exact @boundg22) (by decide) (by decide)

def g25 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg25 : Universal (edge g25) 6 :=
  LeafCertificates.relabel g25 g11 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg11) (by decide)

def g21p1 : Rule (edge g21) :=
  labelled_rule g21 g3 g25 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 6 (by exact @boundg3) (by exact @boundg25) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 12 :=
  by_window ([g21p5, g21p1] : List (Rule (edge g21))).get 12 0 6 (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 12 :=
  combine_pieces g20 g21 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    12 4 (by exact @boundg21) (by exact @boundg15) (by decide) (by decide)

def g18p0 : Rule (edge g18) :=
  labelled_rule g18 g2 g20 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg2) (by exact @boundg20) (by decide) (by decide)

def g26 : Edges 11 := [(0,8), (2,1), (3,1), (4,1), (5,6), (5,7), (9,8), (10,8)]

def g27 : Edges 7 := [(1,0), (2,0), (3,0), (4,5), (4,6)]

theorem boundg27 : Universal (edge g27) 8 :=
  LeafCertificates.relabel g27 g12 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg12) (by decide)

theorem boundg26 : Universal (edge g26) 12 :=
  combine_pieces g26 g11 g27 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @boundg11) (by exact @boundg27) (by decide) (by decide)

def g18p1 : Rule (edge g18) :=
  labelled_rule g18 g26 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg26) (by exact @boundg2) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 20 :=
  ScoreSeed.by_scores ([g18p0, g18p1] : List (Rule (edge g18))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g18) (E:=edge g19) (by decide) middle2 (by decide))

def site020Leaves : Fin 3 ↪ Fin 16 := ⟨([3, 4, 5]).get,by decide⟩
def site020Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site020 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028564460" g17 2 true site020Leaves g18 1 0 site020Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=12) (by exact @boundg18)
    (RootSlack.without_certificate g18 0 g20 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg20))

def site021Leaves : Fin 3 ↪ Fin 16 := ⟨([7, 8, 9]).get,by decide⟩
def site021Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site021 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028564460" g17 6 true site021Leaves g18 1 0 site021Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=12) (by exact @boundg18)
    (RootSlack.without_certificate g18 0 g20 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg20))

def g28 : Edges 16 := [(0,1), (0,13), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6), (10,1), (11,10), (12,10), (14,13), (15,13)]

def g29 : Edges 12 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (10,9), (11,9)]

def g30 : Edges 12 := [(1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (6,7), (6,8), (9,0), (9,10), (9,11)]

noncomputable def middle3grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g30) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g30) middle3grade 20 8 11 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (9,0,false,0), (7,6,true,0), (10,9,true,0), (11,9,true,0), (8,6,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g30) (edge g9) middle3grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg9) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g31 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (9,8), (10,8)]

def g32 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5)]

theorem boundg32 : Universal (edge g32) 11 :=
  LeafCertificates.relabel g32 PortBatch.g775 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg775) (by decide)

theorem boundg31 : Universal (edge g31) 12 :=
  combine_pieces g31 g32 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    11 4 (by exact @boundg32) (by exact @boundg15) (by decide) (by decide)

def g29p0 : Rule (edge g29) :=
  labelled_rule g29 g2 g31 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg2) (by exact @boundg31) (by decide) (by decide)

def g33 : Edges 11 := [(0,8), (2,1), (3,1), (4,1), (6,5), (7,5), (9,8), (10,8)]

def g34 : Edges 7 := [(1,0), (2,0), (3,0), (5,4), (6,4)]

theorem boundg34 : Universal (edge g34) 8 :=
  LeafCertificates.relabel g34 PortBatch.g655 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg33 : Universal (edge g33) 12 :=
  combine_pieces g33 g11 g34 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @boundg11) (by exact @boundg34) (by decide) (by decide)

def g29p1 : Rule (edge g29) :=
  labelled_rule g29 g33 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg33) (by exact @boundg2) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 20 :=
  ScoreSeed.by_scores ([g29p0, g29p1] : List (Rule (edge g29))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g29) (E:=edge g30) (by decide) middle3 (by decide))

def site022Leaves : Fin 3 ↪ Fin 16 := ⟨([3, 4, 5]).get,by decide⟩
def site022Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site022 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028564465" g28 2 true site022Leaves g29 1 0 site022Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=12) (by exact @boundg29)
    (RootSlack.without_certificate g29 0 g31 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg31))

def site023Leaves : Fin 3 ↪ Fin 16 := ⟨([7, 8, 9]).get,by decide⟩
def site023Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site023 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028564465" g28 6 true site023Leaves g29 1 0 site023Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=12) (by exact @boundg29)
    (RootSlack.without_certificate g29 0 g31 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg31))

def g35 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,1), (10,11), (10,12), (13,0), (13,14), (13,15)]

def g36 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11)]

def g37 : Edges 7 := [(1,2), (1,3), (4,0), (4,5), (4,6)]

theorem boundg37 : Universal (edge g37) 8 :=
  LeafCertificates.relabel g37 g34 ([1, 4, 5, 6, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg34) (by decide)

noncomputable def a1roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 7 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 7)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g36) :=
  PortOrder.labelled g36 (PortOrder.four 0 3 7 0) (PortOrder.four 0 3 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests g2 g3 g37 g2) (PortOrder.four_bounds g2 g3 g37 g2 (by exact @boundg2) (by exact @boundg3) (by exact @boundg37) (by exact @boundg2))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g36.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g3 g37 g2) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g36))).get ([a1] : List (PortOrder.Rule (edge g36))).get 22 11 (by decide) (by decide) (by decide)

def g38 : Edges 11 := [(0,1), (5,1), (5,6), (5,7), (8,0), (8,9), (8,10)]

def g39 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,0), (5,6), (5,7)]

theorem boundg39 : Universal (edge g39) 12 :=
  LeafCertificates.relabel g39 PortBatch.g661 ([1, 0, 5, 6, 7, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg661) (by decide)

theorem boundg38 : Universal (edge g38) 12 :=
  combine_pieces g38 g39 g3 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 3 (by exact @boundg39) (by exact @boundg3) (by decide) (by decide)

def site024Leaves : Fin 3 ↪ Fin 16 := ⟨([7, 8, 9]).get,by decide⟩
def site024Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site024 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028564943" g35 6 true site024Leaves g36 1 2 site024Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=12) (by exact @boundg36)
    (RootSlack.without_certificate g36 2 g38 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg38))

def g40 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,1), (11,10), (12,10), (13,0), (13,14), (13,15)]

def g41 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,0), (9,10), (9,11)]

noncomputable def middle4grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g41) 21 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g41) middle4grade 21 9 10 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (6,1,false,0), (9,0,false,0), (10,9,true,0), (11,9,true,0), (7,6,false,0), (8,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g41) (edge g9) middle4grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg9) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g42 : Edges 11 := [(0,1), (5,1), (6,5), (7,5), (8,0), (8,9), (8,10)]

def g43 : Edges 8 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6), (5,7)]

def g44 : Edges 7 := [(0,1), (2,1), (3,2), (4,2)]

def g45 : Edges 5 := [(0,1), (2,1), (3,2), (4,2)]

theorem boundg45 : Universal (edge g45) 5 :=
  LeafCertificates.relabel g45 PortBatch.g358 ([2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

theorem boundg44 : Universal (edge g44) 7 :=
  combine_pieces g44 g45 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    5 2 (by exact @boundg45) (by exact @boundg24) (by decide) (by decide)

def g43p5 : Rule (edge g43) :=
  labelled_rule g43 g2 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg2) (by exact @boundg44) (by decide) (by decide)

def g46 : Edges 3 := [(0,1), (0,2)]

def g47 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg46 : Universal (edge g46) 4 :=
  LeafCertificates.relabel g46 g15 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg15) (by decide)

theorem boundg47 : Universal (edge g47) 5 :=
  LeafCertificates.relabel g47 PortPilot.g16 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

def g43p0 : Rule (edge g43) :=
  labelled_rule g43 g46 g47 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg46) (by exact @boundg47) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 11 :=
  by_window ([g43p5, g43p0] : List (Rule (edge g43))).get 11 0 5 (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 11 :=
  combine_pieces g42 g43 g3 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg43) (by exact @boundg3) (by decide) (by decide)

def g41p2 : Rule (edge g41) :=
  labelled_rule g41 g2 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg2) (by exact @boundg42) (by decide) (by decide)

def g48 : Edges 11 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,0), (8,9), (8,10)]

theorem boundg48 : Universal (edge g48) 12 :=
  LeafCertificates.relabel g48 g26 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg26) (by decide)

def g41p1 : Rule (edge g41) :=
  labelled_rule g41 g48 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg48) (by exact @boundg2) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 21 :=
  ScoreSeed.by_scores ([g41p2, g41p1] : List (Rule (edge g41))).get 21 9 10 (by decide) middle4

def site025Leaves : Fin 3 ↪ Fin 16 := ⟨([7, 8, 9]).get,by decide⟩
def site025Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site025 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028564949" g40 6 true site025Leaves g41 1 2 site025Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=21) (C:=11) (by exact @boundg41)
    (RootSlack.without_certificate g41 2 g42 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg42))

def g49 : Edges 16 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6), (10,1), (10,11), (10,12), (13,0), (13,14), (13,15)]

def g50 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11)]

def g51 : Edges 12 := [(0,9), (1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (7,6), (8,6), (10,9), (11,9)]

noncomputable def middle5grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g51) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g51) middle5grade 20 8 11 {2}
    [(1,2,false,0), (0,1,true,0), (6,1,true,0), (9,0,true,0), (7,6,false,0), (8,6,false,0), (10,9,false,0), (11,9,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g51) (edge g9) middle5grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg9) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g52 : Edges 11 := [(2,1), (3,1), (4,1), (5,6), (5,7), (8,0), (8,9), (8,10)]

theorem boundg52 : Universal (edge g52) 12 :=
  LeafCertificates.relabel g52 g10 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg10) (by decide)

def g50p1 : Rule (edge g50) :=
  labelled_rule g50 g52 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg52) (by exact @boundg2) (by decide) (by decide)

def g53 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,2), (8,0), (8,9), (8,10)]

def g54 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8)]

def g55 : Edges 8 := [(0,1), (2,1), (3,2), (4,2), (5,2)]

def g56 : Edges 6 := [(0,1), (2,1), (3,2), (4,2), (5,2)]

def g57 : Edges 2 := [(0,1)]

theorem boundg57 : Universal (edge g57) 2 :=
  LeafCertificates.relabel g57 PortPilot.g5 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g56p2 : Rule (edge g56) :=
  labelled_rule g56 g3 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 2 (by exact @boundg3) (by exact @boundg57) (by decide) (by decide)

def g56p3 : Rule (edge g56) :=
  labelled_rule g56 g2 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg2) (by exact @boundg45) (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 8 :=
  by_window ([g56p2, g56p3] : List (Rule (edge g56))).get 8 0 2 (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 8 :=
  combine_pieces g55 g56 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg56) (by exact @boundg24) (by decide) (by decide)

def g54p6 : Rule (edge g54) :=
  labelled_rule g54 g2 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg2) (by exact @boundg55) (by decide) (by decide)

def g54p0 : Rule (edge g54) :=
  labelled_rule g54 g46 g23 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg46) (by exact @boundg23) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 14 :=
  by_window ([g54p6, g54p0] : List (Rule (edge g54))).get 14 0 7 (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 14 :=
  combine_pieces g53 g54 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @boundg54) (by exact @boundg24) (by decide) (by decide)

def g50p6 : Rule (edge g50) :=
  labelled_rule g50 g2 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg2) (by exact @boundg53) (by decide) (by decide)

def g50p0 : Rule (edge g50) :=
  labelled_rule g50 g46 g21 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg46) (by exact @boundg21) (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 20 :=
  ScoreSeed.by_scores ([g50p1, g50p6, g50p0] : List (Rule (edge g50))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g50) (E:=edge g51) (by decide) middle5 (by decide))

def site026Leaves : Fin 3 ↪ Fin 16 := ⟨([3, 4, 5]).get,by decide⟩
def site026Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site026 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028564997" g49 2 true site026Leaves g50 1 6 site026Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=14) (by exact @boundg50)
    (RootSlack.without_certificate g50 6 g53 ([0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg53))

def site027Leaves : Fin 3 ↪ Fin 16 := ⟨([7, 8, 9]).get,by decide⟩
def site027Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site027 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028564997" g49 6 true site027Leaves g50 1 6 site027Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=14) (by exact @boundg50)
    (RootSlack.without_certificate g50 6 g53 ([0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg53))

def g58 : Edges 16 := [(1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9), (10,0), (10,11), (10,15), (12,11), (13,11), (14,11)]

def g59 : Edges 12 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,6)]

def g60 : Edges 12 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,0), (6,7), (6,11), (8,7), (9,7), (10,7)]

noncomputable def middle6grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g60) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g60) middle6grade 20 9 11 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,0,false,0), (7,6,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,6,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g60) (edge g9) middle6grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg9) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g61 : Edges 11 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (10,6)]

def g62 : Edges 8 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6)]

def g63 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (6,5)]

theorem boundg63 : Universal (edge g63) 7 :=
  LeafCertificates.relabel g63 PortPilot.g9 ([5, 1, 2, 3, 4, 6, 0]).get true (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

def g62p0 : Rule (edge g62) :=
  labelled_rule g62 g2 g63 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg2) (by exact @boundg63) (by decide) (by decide)

def g64 : Edges 4 := [(0,1), (0,2), (3,2)]

theorem boundg64 : Universal (edge g64) 4 :=
  LeafCertificates.relabel g64 PortBatch.g8 ([1, 2, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g62p2 : Rule (edge g62) :=
  labelled_rule g62 g3 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg3) (by exact @boundg64) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 10 :=
  by_window ([g62p0, g62p2] : List (Rule (edge g62))).get 10 0 4 (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 11 :=
  combine_pieces g61 g62 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7]).get
    10 3 (by exact @boundg62) (by exact @boundg3) (by decide) (by decide)

def g59p7 : Rule (edge g59) :=
  labelled_rule g59 g2 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg2) (by exact @boundg61) (by decide) (by decide)

def g65 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9)]

def g66 : Edges 5 := [(0,1), (0,2), (0,3)]

theorem boundg66 : Universal (edge g66) 6 :=
  LeafCertificates.relabel g66 PortBatch.g446 ([2, 1, 3, 4, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

theorem boundg65 : Universal (edge g65) 12 :=
  combine_pieces g65 g56 g66 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 6 (by exact @boundg56) (by exact @boundg66) (by decide) (by decide)

def g59p6 : Rule (edge g59) :=
  labelled_rule g59 g65 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg65) (by exact @boundg2) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 20 :=
  ScoreSeed.by_scores ([g59p7, g59p6] : List (Rule (edge g59))).get 20 8 10 (by decide) (PortOrder.turn_middle (D:=edge g59) (E:=edge g60) (by decide) middle6 (by decide))

def site028Leaves : Fin 3 ↪ Fin 16 := ⟨([3, 4, 5]).get,by decide⟩
def site028Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site028 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028623797" g58 2 false site028Leaves g59 1 7 site028Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=11) (by exact @boundg59)
    (RootSlack.without_certificate g59 7 g61 ([0, 1, 2, 3, 4, 5, 6, 0, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg61))

def site029Leaves : Fin 3 ↪ Fin 16 := ⟨([7, 8, 9]).get,by decide⟩
def site029Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site029 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028623797" g58 6 false site029Leaves g59 1 7 site029Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=11) (by exact @boundg59)
    (RootSlack.without_certificate g59 7 g61 ([0, 1, 2, 3, 4, 5, 6, 0, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg61))

def g67 : Edges 16 := [(1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (7,6), (8,6), (9,6), (10,0), (10,11), (10,15), (12,11), (13,11), (14,11)]

def g68 : Edges 12 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,6)]

def g69 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5)]

def g70 : Edges 6 := [(0,1), (2,1), (2,3), (2,4), (2,5)]

theorem boundg70 : Universal (edge g70) 10 :=
  LeafCertificates.relabel g70 PortBatch.g546 ([5, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg546) (by decide)

theorem boundg69 : Universal (edge g69) 10 :=
  combine_pieces g69 g70 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    10 1 (by exact @boundg70) (by exact @boundg9) (by decide) (by decide)

noncomputable def a2roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 7 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g68) :=
  PortOrder.labelled g68 (PortOrder.four 0 3 7 0) (PortOrder.four 0 3 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g2 g3 g69 g2) (PortOrder.four_bounds g2 g3 g69 g2 (by exact @boundg2) (by exact @boundg3) (by exact @boundg69) (by exact @boundg2))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g68.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g3 g69 g2) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g68))).get ([a2] : List (PortOrder.Rule (edge g68))).get 22 11 (by decide) (by decide) (by decide)

def g71 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8), (6,9), (10,5)]

def g72 : Edges 6 := [(1,0), (1,2), (1,3), (1,4), (5,0)]

def g73 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg72 : Universal (edge g72) 10 :=
  LeafCertificates.relabel g72 g70 ([1, 2, 3, 4, 5, 0]).get false (by decide) (by decide) (by exact @boundg70) (by decide)

theorem boundg73 : Universal (edge g73) 8 :=
  LeafCertificates.relabel g73 PortBatch.g84 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg71 : Universal (edge g71) 14 :=
  combine_pieces g71 g72 g73 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 8 (by exact @boundg72) (by exact @boundg73) (by decide) (by decide)

def site030Leaves : Fin 3 ↪ Fin 16 := ⟨([3, 4, 5]).get,by decide⟩
def site030Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site030 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028623845" g67 2 false site030Leaves g68 1 0 site030Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=14) (by exact @boundg68)
    (RootSlack.without_certificate g68 0 g71 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg71))

def g74 : Edges 16 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (11,10), (11,12), (11,13), (11,14), (15,0)]

def g75 : Edges 12 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,0)]

noncomputable def middle7grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g75) 21 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g75) middle7grade 21 8 11 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (4,2,true,0), (5,2,true,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g75) (edge g9) middle7grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg9) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g76 : Edges 11 := [(0,1), (0,5), (6,5), (6,7), (6,8), (6,9), (10,0)]

def g77 : Edges 8 := [(0,1), (0,2), (3,2), (3,4), (3,5), (3,6), (7,0)]

theorem boundg77 : Universal (edge g77) 12 :=
  LeafCertificates.relabel g77 PortBatch.g364 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg364) (by decide)

theorem boundg76 : Universal (edge g76) 12 :=
  combine_pieces g76 g77 g3 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 3 (by exact @boundg77) (by exact @boundg3) (by decide) (by decide)

def g75p2 : Rule (edge g75) :=
  labelled_rule g75 g2 g76 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg2) (by exact @boundg76) (by decide) (by decide)

def g78 : Edges 11 := [(0,5), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8), (6,9), (10,0)]

def g79 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0)]

def g80 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg79 : Universal (edge g79) 11 :=
  LeafCertificates.relabel g79 PortBatch.g623 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg623) (by decide)

theorem boundg80 : Universal (edge g80) 6 :=
  LeafCertificates.relabel g80 g25 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg25) (by decide)

theorem boundg78 : Universal (edge g78) 13 :=
  combine_pieces g78 g79 g80 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 6 (by exact @boundg79) (by exact @boundg80) (by decide) (by decide)

def g75p1 : Rule (edge g75) :=
  labelled_rule g75 g78 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg78) (by exact @boundg2) (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 21 :=
  ScoreSeed.by_scores ([g75p2, g75p1] : List (Rule (edge g75))).get 21 8 11 (by decide) middle7

def site031Leaves : Fin 3 ↪ Fin 16 := ⟨([7, 8, 9]).get,by decide⟩
def site031Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site031 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028624606" g74 6 true site031Leaves g75 1 2 site031Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=21) (C:=12) (by exact @boundg75)
    (RootSlack.without_certificate g75 2 g76 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg76))

def g81 : Edges 16 := [(0,1), (0,10), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6), (11,10), (11,12), (11,13), (11,14), (15,0)]

def g82 : Edges 12 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,0)]

noncomputable def middle8grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g82) 20 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g82) middle8grade 20 7 10 {2}
    [(1,2,true,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g82) (edge g9) middle8grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg9) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g83 : Edges 11 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (10,0)]

def g84 : Edges 8 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0)]

theorem boundg84 : Universal (edge g84) 10 :=
  LeafCertificates.relabel g84 PortBatch.g375 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg375) (by decide)

theorem boundg83 : Universal (edge g83) 11 :=
  combine_pieces g83 g84 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7]).get
    10 3 (by exact @boundg84) (by exact @boundg3) (by decide) (by decide)

def g82p7 : Rule (edge g82) :=
  labelled_rule g82 g2 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg2) (by exact @boundg83) (by decide) (by decide)

def g85 : Edges 11 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0)]

def g86 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg86 : Universal (edge g86) 6 :=
  LeafCertificates.relabel g86 g80 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg80) (by decide)

theorem boundg85 : Universal (edge g85) 13 :=
  combine_pieces g85 g79 g86 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 6 (by exact @boundg79) (by exact @boundg86) (by decide) (by decide)

def g82p1 : Rule (edge g82) :=
  labelled_rule g82 g85 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg85) (by exact @boundg2) (by decide) (by decide)

theorem boundg82 : Universal (edge g82) 20 :=
  ScoreSeed.by_scores ([g82p7, g82p1] : List (Rule (edge g82))).get 20 7 10 (by decide) middle8

def site032Leaves : Fin 3 ↪ Fin 16 := ⟨([3, 4, 5]).get,by decide⟩
def site032Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site032 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028624654" g81 2 true site032Leaves g82 1 7 site032Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=11) (by exact @boundg82)
    (RootSlack.without_certificate g82 7 g83 ([0, 1, 2, 3, 4, 5, 6, 0, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg83))

def site033Leaves : Fin 3 ↪ Fin 16 := ⟨([7, 8, 9]).get,by decide⟩
def site033Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site033 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028624654" g81 6 true site033Leaves g82 1 7 site033Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=11) (by exact @boundg82)
    (RootSlack.without_certificate g82 7 g83 ([0, 1, 2, 3, 4, 5, 6, 0, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg83))

def g87 : Edges 16 := [(1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9), (10,0), (10,11), (12,11), (13,11), (14,11), (15,0)]

def g88 : Edges 12 := [(0,1), (0,6), (0,11), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10)]

def g89 : Edges 12 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (9,7), (10,7), (11,0)]

noncomputable def middle9grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g89) 21 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g89) middle9grade 21 9 12 {2}
    [(1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g89) (edge g9) middle9grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @boundg9) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g90 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9)]

def g91 : Edges 6 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg91 : Universal (edge g91) 7 :=
  LeafCertificates.relabel g91 PortBatch.g373 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg373) (by decide)

theorem boundg90 : Universal (edge g90) 12 :=
  combine_pieces g90 g73 g91 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5]).get
    8 7 (by exact @boundg73) (by exact @boundg91) (by decide) (by decide)

def g88p0 : Rule (edge g88) :=
  labelled_rule g88 g2 g90 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg2) (by exact @boundg90) (by decide) (by decide)

def g92 : Edges 11 := [(0,5), (0,10), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9)]

def g93 : Edges 7 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5)]

theorem boundg93 : Universal (edge g93) 12 :=
  LeafCertificates.relabel g93 PortBatch.g613 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg613) (by decide)

theorem boundg92 : Universal (edge g92) 13 :=
  combine_pieces g92 g93 g86 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @boundg93) (by exact @boundg86) (by decide) (by decide)

def g88p1 : Rule (edge g88) :=
  labelled_rule g88 g92 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg92) (by exact @boundg2) (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 21 :=
  ScoreSeed.by_scores ([g88p0, g88p1] : List (Rule (edge g88))).get 21 8 11 (by decide) (PortOrder.turn_middle (D:=edge g88) (E:=edge g89) (by decide) middle9 (by decide))

def site034Leaves : Fin 3 ↪ Fin 16 := ⟨([3, 4, 5]).get,by decide⟩
def site034Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site034 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028625237" g87 2 false site034Leaves g88 1 0 site034Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=21) (C:=12) (by exact @boundg88)
    (RootSlack.without_certificate g88 0 g90 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg90))

def site035Leaves : Fin 3 ↪ Fin 16 := ⟨([7, 8, 9]).get,by decide⟩
def site035Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site035 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028625237" g87 6 false site035Leaves g88 1 0 site035Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=21) (C:=12) (by exact @boundg88)
    (RootSlack.without_certificate g88 0 g90 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg90))

end SumnerLocal.ThreeArmBounds.Pivot.ForkSavingsGroup1
