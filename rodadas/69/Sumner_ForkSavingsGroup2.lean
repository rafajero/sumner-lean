import Sumner_ForkSavingsLabels
import Sumner_RootSlackLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkSavingsGroup2
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (7,6), (8,6), (9,6), (10,0), (10,11), (12,11), (13,11), (14,11), (15,0)]

def g1 : Edges 12 := [(0,1), (0,6), (0,11), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10)]

def g2 : Edges 1 := []

theorem boundg2 : Universal (edge g2) 1 :=
  LeafCertificates.relabel g2 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 12 → ℕ := ([0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g1) 22 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1) middle0grade 22 9 12 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,false,0), (6,0,true,0), (11,0,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1) (edge g2) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g3 : Edges 0 := []

def g4 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8), (6,9)]

theorem boundg3 : Universal (edge g3) 0 :=
  LeafCertificates.relabel g3 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g5 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

def g6 : Edges 6 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg5 : Universal (edge g5) 8 :=
  LeafCertificates.relabel g5 PortBatch.g84 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg6 : Universal (edge g6) 8 :=
  LeafCertificates.relabel g6 PortBatch.g618 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg618) (by decide)

theorem boundg4 : Universal (edge g4) 13 :=
  combine_pieces g4 g5 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g1p0 : Rule (edge g1) :=
  labelled_rule g1 g3 g4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g7 : Edges 11 := [(0,5), (0,10), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8), (6,9)]

def g8 : Edges 7 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5)]

def g9 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg8 : Universal (edge g8) 12 :=
  LeafCertificates.relabel g8 PortBatch.g613 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg613) (by decide)

theorem boundg9 : Universal (edge g9) 6 :=
  LeafCertificates.relabel g9 PortPilot.g40 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg7 : Universal (edge g7) 13 :=
  combine_pieces g7 g8 g9 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

def g1p1 : Rule (edge g1) :=
  labelled_rule g1 g7 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg7) (by exact @boundg3) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 22 :=
  ScoreSeed.by_scores ([g1p0, g1p1] : List (Rule (edge g1))).get 22 9 12 (by decide) middle0

def site036Leaves : Fin 3 ↪ Fin 16 := ⟨([3, 4, 5]).get,by decide⟩
def site036Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site036 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-028625261" g0 2 false site036Leaves g1 1 0 site036Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=13) (by exact @boundg1)
    (RootSlack.without_certificate g1 0 g4 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg4))

def g10 : Edges 16 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,0), (7,8), (9,8), (10,8), (11,0), (11,12), (11,13), (11,14), (11,15)]

def g11 : Edges 12 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11)]

def g12 : Edges 11 := [(0,1), (2,3), (4,3), (5,3), (6,7), (6,8), (6,9), (6,10)]

def g13 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

def g14 : Edges 6 := [(0,1), (2,3), (4,3), (5,3)]

theorem boundg13 : Universal (edge g13) 8 :=
  LeafCertificates.relabel g13 g5 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg5) (by decide)

theorem boundg14 : Universal (edge g14) 6 :=
  LeafCertificates.relabel g14 PortPilot.g39 ([0, 5, 2, 1, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

theorem boundg12 : Universal (edge g12) 11 :=
  combine_pieces g12 g13 g14 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

def g11p0 : Rule (edge g11) :=
  labelled_rule g11 g12 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg12) (by exact @boundg3) (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 22 :=
  by_window ([g11p0] : List (Rule (edge g11))).get 22 11 0 (by decide) (by decide)

def g15 : Edges 11 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4)]

def g16 : Edges 7 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4)]

def g17 : Edges 4 := []

def g16p0 : Rule (edge g16) :=
  labelled_rule g16 g14 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg14) (by exact @boundg3) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 12 :=
  by_window ([g16p0] : List (Rule (edge g16))).get 12 6 0 (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 4 :=
  LeafCertificates.relabel g17 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg15 : Universal (edge g15) 12 :=
  combine_pieces g15 g16 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 4 (by exact @boundg16) (by exact @boundg17) (by decide) (by decide)

def site037Leaves : Fin 3 ↪ Fin 16 := ⟨([4, 5, 6]).get,by decide⟩
def site037Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site037 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-118500068" g10 3 true site037Leaves g11 2 7 site037Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=12) (by exact @boundg11)
    (RootSlack.without_certificate g11 7 g15 ([0, 1, 2, 3, 4, 5, 6, 0, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg15))

def g18 : Edges 16 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,0), (7,8), (9,8), (10,8), (11,0), (12,11), (13,11), (14,11), (15,11)]

def g19 : Edges 12 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7)]

def g20 : Edges 12 := [(0,1), (0,3), (0,7), (2,1), (4,3), (4,5), (4,6), (7,8), (7,9), (7,10), (7,11)]

noncomputable def middle1grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g20) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g20) middle1grade 20 8 10 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (1,0,true,0), (3,0,true,0), (4,3,false,0), (5,4,true,0), (6,4,true,0), (2,1,false,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g20) (edge g2) middle1grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g21 : Edges 11 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6)]

def g22 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

theorem boundg22 : Universal (edge g22) 8 :=
  LeafCertificates.relabel g22 g13 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg13) (by decide)

theorem boundg21 : Universal (edge g21) 11 :=
  combine_pieces g21 g22 g14 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @boundg22) (by exact @boundg14) (by decide) (by decide)

def g19p0 : Rule (edge g19) :=
  labelled_rule g19 g21 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg21) (by exact @boundg3) (by decide) (by decide)

def g23 : Edges 11 := [(1,0), (1,2), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6)]

def g24 : Edges 8 := [(1,0), (1,2), (3,0), (4,3), (5,3), (6,3), (7,3)]

def g25 : Edges 3 := [(1,0), (2,0)]

def g26 : Edges 7 := [(0,1), (3,2), (4,2), (5,2), (6,2)]

theorem boundg26 : Universal (edge g26) 8 :=
  LeafCertificates.relabel g26 PortBatch.g130 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg130) (by decide)

def g24p0 : Rule (edge g24) :=
  labelled_rule g24 g26 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg26) (by exact @boundg3) (by decide) (by decide)

def g27 : Edges 3 := [(1,0), (1,2)]

theorem boundg27 : Universal (edge g27) 4 :=
  LeafCertificates.relabel g27 PortPilot.g36 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

def g24p3 : Rule (edge g24) :=
  labelled_rule g24 g17 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @boundg17) (by exact @boundg27) (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 12 :=
  by_window ([g24p0, g24p3] : List (Rule (edge g24))).get 12 4 0 (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 4 :=
  LeafCertificates.relabel g25 g27 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg27) (by decide)

theorem boundg23 : Universal (edge g23) 12 :=
  combine_pieces g23 g24 g25 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @boundg24) (by exact @boundg25) (by decide) (by decide)

def g19p3 : Rule (edge g19) :=
  labelled_rule g19 g3 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg3) (by exact @boundg23) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 20 :=
  ScoreSeed.by_scores ([g19p0, g19p3] : List (Rule (edge g19))).get 20 9 11 (by decide) (PortOrder.turn_middle (D:=edge g19) (E:=edge g20) (by decide) middle1 (by decide))

def site038Leaves : Fin 3 ↪ Fin 16 := ⟨([4, 5, 6]).get,by decide⟩
def site038Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site038 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-118500072" g18 3 true site038Leaves g19 2 3 site038Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=12) (by exact @boundg19)
    (RootSlack.without_certificate g19 3 g23 ([0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg23))

def g28 : Edges 16 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,0), (8,7), (8,9), (8,10), (11,0), (11,12), (11,13), (11,14), (11,15)]

def g29 : Edges 12 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (7,8), (7,9), (7,10), (7,11)]

def g30 : Edges 11 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6)]

def g31 : Edges 7 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6)]

def g32 : Edges 6 := [(1,0), (1,2), (3,0)]

theorem boundg32 : Universal (edge g32) 6 :=
  LeafCertificates.relabel g32 PortBatch.g15 ([2, 0, 1, 5, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg15) (by decide)

def g31p4 : Rule (edge g31) :=
  labelled_rule g31 g3 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg32) (by decide) (by decide)

def g33 : Edges 3 := [(0,1), (0,2)]

theorem boundg33 : Universal (edge g33) 4 :=
  LeafCertificates.relabel g33 g25 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg25) (by decide)

def g31p3 : Rule (edge g31) :=
  labelled_rule g31 g33 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg33) (by exact @boundg27) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 10 :=
  by_window ([g31p4, g31p3] : List (Rule (edge g31))).get 10 0 4 (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 11 :=
  combine_pieces g30 g31 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @boundg31) (by exact @boundg17) (by decide) (by decide)

def g29p7 : Rule (edge g29) :=
  labelled_rule g29 g3 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg30) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 22 :=
  by_window ([g29p7] : List (Rule (edge g29))).get 22 0 11 (by decide) (by decide)

def site039Leaves : Fin 3 ↪ Fin 16 := ⟨([4, 5, 6]).get,by decide⟩
def site039Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site039 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-118500073" g28 3 true site039Leaves g29 2 7 site039Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=11) (by exact @boundg29)
    (RootSlack.without_certificate g29 7 g30 ([0, 1, 2, 3, 4, 5, 6, 0, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg30))

def g34 : Edges 16 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,0), (8,7), (8,9), (8,10), (11,0), (12,11), (13,11), (14,11), (15,11)]

def g35 : Edges 12 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7)]

def g36 : Edges 11 := [(1,0), (1,2), (3,0), (6,0), (7,6), (8,6), (9,6), (10,6)]

def g37 : Edges 9 := [(1,0), (1,2), (3,0), (4,0), (5,4), (6,4), (7,4), (8,4)]

def g38 : Edges 2 := []

def g39 : Edges 8 := [(0,1), (4,3), (5,3), (6,3), (7,3)]

theorem boundg39 : Universal (edge g39) 8 :=
  LeafCertificates.relabel g39 PortBatch.g528 ([1, 0, 7, 3, 2, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg528) (by decide)

def g37p0 : Rule (edge g37) :=
  labelled_rule g37 g39 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg39) (by exact @boundg3) (by decide) (by decide)

def g40 : Edges 4 := [(1,0), (1,2), (3,0)]

theorem boundg40 : Universal (edge g40) 4 :=
  LeafCertificates.relabel g40 PortBatch.g8 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g37p4 : Rule (edge g37) :=
  labelled_rule g37 g17 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @boundg17) (by exact @boundg40) (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 12 :=
  by_window ([g37p0, g37p4] : List (Rule (edge g37))).get 12 4 0 (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 2 :=
  LeafCertificates.relabel g38 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg36 : Universal (edge g36) 12 :=
  combine_pieces g36 g37 g38 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg37) (by exact @boundg38) (by decide) (by decide)

def g35p4 : Rule (edge g35) :=
  labelled_rule g35 g3 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg3) (by exact @boundg36) (by decide) (by decide)

def g35p7 : Rule (edge g35) :=
  labelled_rule g35 g17 g31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 10 (by exact @boundg17) (by exact @boundg31) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 20 :=
  by_window ([g35p4, g35p7] : List (Rule (edge g35))).get 20 0 10 (by decide) (by decide)

def site040Leaves : Fin 3 ↪ Fin 16 := ⟨([4, 5, 6]).get,by decide⟩
def site040Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site040 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-118500077" g34 3 true site040Leaves g35 2 4 site040Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=12) (by exact @boundg35)
    (RootSlack.without_certificate g35 4 g36 ([0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg36))

def g41 : Edges 16 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,0), (8,7), (9,8), (10,8), (11,0), (11,12), (11,13), (11,14), (11,15)]

def g42 : Edges 12 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11)]

def g43 : Edges 12 := [(0,1), (0,3), (0,7), (2,1), (3,4), (4,5), (4,6), (8,7), (9,7), (10,7), (11,7)]

noncomputable def middle2grade : Fin 12 → ℕ := ([0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g43) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g43) middle2grade 20 9 10 {4}
    [(3,4,false,0), (0,3,false,0), (1,0,true,0), (7,0,true,0), (2,1,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (5,4,true,0), (6,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g43) (edge g2) middle2grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g44 : Edges 11 := [(0,1), (3,2), (4,3), (5,3), (6,7), (6,8), (6,9), (6,10)]

def g45 : Edges 6 := [(0,1), (3,2), (4,3), (5,3)]

theorem boundg45 : Universal (edge g45) 6 :=
  LeafCertificates.relabel g45 PortPilot.g15 ([0, 5, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg15) (by decide)

theorem boundg44 : Universal (edge g44) 11 :=
  combine_pieces g44 g13 g45 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @boundg13) (by exact @boundg45) (by decide) (by decide)

def g42p0 : Rule (edge g42) :=
  labelled_rule g42 g44 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg44) (by exact @boundg3) (by decide) (by decide)

def g46 : Edges 11 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4)]

def g47 : Edges 7 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4)]

def g48 : Edges 6 := [(2,0), (3,2), (4,3), (5,3)]

theorem boundg48 : Universal (edge g48) 6 :=
  LeafCertificates.relabel g48 PortBatch.g306 ([4, 5, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

def g47p1 : Rule (edge g47) :=
  labelled_rule g47 g3 g48 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg48) (by decide) (by decide)

def g47p4 : Rule (edge g47) :=
  labelled_rule g47 g38 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg38) (by exact @boundg40) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 8 :=
  by_window ([g47p1, g47p4] : List (Rule (edge g47))).get 8 0 4 (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 11 :=
  combine_pieces g46 g47 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @boundg47) (by exact @boundg17) (by decide) (by decide)

def g42p7 : Rule (edge g42) :=
  labelled_rule g42 g3 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg46) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 20 :=
  ScoreSeed.by_scores ([g42p0, g42p7] : List (Rule (edge g42))).get 20 9 10 (by decide) (PortOrder.turn_middle (D:=edge g42) (E:=edge g43) (by decide) middle2 (by decide))

def site041Leaves : Fin 3 ↪ Fin 16 := ⟨([4, 5, 6]).get,by decide⟩
def site041Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site041 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-118500083" g41 3 true site041Leaves g42 2 7 site041Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=11) (by exact @boundg42)
    (RootSlack.without_certificate g42 7 g46 ([0, 1, 2, 3, 4, 5, 6, 0, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg46))

def g49 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (13,12), (14,12), (15,12)]

def g50 : Edges 12 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0)]

def g51 : Edges 11 := [(1,2), (3,2), (4,2), (5,0), (6,5), (7,6), (8,7), (9,7), (10,0)]

def g52 : Edges 7 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0)]

def g53 : Edges 4 := [(0,1), (2,1), (3,1)]

def g54 : Edges 4 := [(1,0), (2,1), (3,0)]

theorem boundg54 : Universal (edge g54) 4 :=
  LeafCertificates.relabel g54 PortPilot.g29 ([1, 0, 3, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g52p3 : Rule (edge g52) :=
  labelled_rule g52 g38 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3)]).get
    2 4 (by exact @boundg38) (by exact @boundg54) (by decide) (by decide)

def g55 : Edges 6 := [(1,0), (2,1), (3,2), (4,3), (5,0)]

def g56 : Edges 3 := [(1,0), (2,1)]

def g57 : Edges 2 := [(1,0)]

theorem boundg56 : Universal (edge g56) 3 :=
  LeafCertificates.relabel g56 PortPilot.g22 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

theorem boundg57 : Universal (edge g57) 2 :=
  LeafCertificates.relabel g57 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g55p1 : Rule (edge g55) :=
  labelled_rule g55 g56 g57 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1)]).get
    3 2 (by exact @boundg56) (by exact @boundg57) (by decide) (by decide)

def g55p3 : Rule (edge g55) :=
  labelled_rule g55 g2 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg54) (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 7 :=
  by_window ([g55p1, g55p3] : List (Rule (edge g55))).get 7 1 2 (by decide) (by decide)

def g52p4 : Rule (edge g52) :=
  labelled_rule g52 g3 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg3) (by exact @boundg55) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 9 :=
  by_window ([g52p3, g52p4] : List (Rule (edge g52))).get 9 0 4 (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 6 :=
  LeafCertificates.relabel g53 g9 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg9) (by decide)

theorem boundg51 : Universal (edge g51) 13 :=
  combine_pieces g51 g52 g53 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 6 (by exact @boundg52) (by exact @boundg53) (by decide) (by decide)

def g50p1 : Rule (edge g50) :=
  labelled_rule g50 g3 g51 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg51) (by decide) (by decide)

def g58 : Edges 4 := [(1,0), (2,1), (3,1)]

def g59 : Edges 7 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0)]

theorem boundg58 : Universal (edge g58) 5 :=
  LeafCertificates.relabel g58 PortPilot.g16 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

theorem boundg59 : Universal (edge g59) 10 :=
  LeafCertificates.relabel g59 g31 ([1, 0, 3, 4, 5, 6, 2]).get true (by decide) (by decide) (by exact @boundg31) (by decide)

def g50p6 : Rule (edge g50) :=
  labelled_rule g50 g58 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6)]).get
    5 10 (by exact @boundg58) (by exact @boundg59) (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 20 :=
  by_window ([g50p1, g50p6] : List (Rule (edge g50))).get 20 0 10 (by decide) (by decide)

def site042Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site042Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site042 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-124412042" g49 12 true site042Leaves g50 11 1 site042Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=13) (by exact @boundg50)
    (RootSlack.without_certificate g50 1 g51 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg51))

def g60 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (13,12), (14,12), (15,12)]

def g61 : Edges 12 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0)]

def g62 : Edges 12 := [(0,1), (0,6), (0,11), (2,1), (2,3), (4,3), (5,3), (6,7), (7,8), (8,9), (8,10)]

noncomputable def middle3grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g62) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g62) middle3grade 20 8 10 {8}
    [(7,8,false,0), (6,7,false,0), (0,6,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g62) (edge g2) middle3grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g63 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7)]

def g64 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

def g65 : Edges 6 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg64 : Universal (edge g64) 8 :=
  LeafCertificates.relabel g64 PortBatch.g33 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

theorem boundg65 : Universal (edge g65) 6 :=
  LeafCertificates.relabel g65 g48 ([0, 2, 3, 4, 5, 1]).get false (by decide) (by decide) (by exact @boundg48) (by decide)

theorem boundg63 : Universal (edge g63) 11 :=
  combine_pieces g63 g64 g65 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 6 (by exact @boundg64) (by exact @boundg65) (by decide) (by decide)

def g61p0 : Rule (edge g61) :=
  labelled_rule g61 g63 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg63) (by exact @boundg3) (by decide) (by decide)

def g66 : Edges 11 := [(1,0), (1,2), (5,0), (6,5), (7,6), (8,7), (9,7), (10,0)]

def g67 : Edges 9 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,5), (7,5), (8,0)]

def g68 : Edges 8 := [(0,1), (3,2), (4,3), (5,4), (6,4)]

def g69 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

def g70 : Edges 3 := [(0,1)]

theorem boundg69 : Universal (edge g69) 6 :=
  LeafCertificates.relabel g69 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg70 : Universal (edge g70) 3 :=
  LeafCertificates.relabel g70 PortBatch.g117 ([0, 2, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

theorem boundg68 : Universal (edge g68) 8 :=
  combine_pieces g68 g69 g70 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2]).get
    6 3 (by exact @boundg69) (by exact @boundg70) (by decide) (by decide)

def g67p0 : Rule (edge g67) :=
  labelled_rule g67 g68 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg68) (by exact @boundg3) (by decide) (by decide)

def g67p3 : Rule (edge g67) :=
  labelled_rule g67 g58 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3)]).get
    5 4 (by exact @boundg58) (by exact @boundg40) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 12 :=
  by_window ([g67p0, g67p3] : List (Rule (edge g67))).get 12 5 0 (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 12 :=
  combine_pieces g66 g67 g38 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg67) (by exact @boundg38) (by decide) (by decide)

def g61p3 : Rule (edge g61) :=
  labelled_rule g61 g3 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg3) (by exact @boundg66) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 20 :=
  ScoreSeed.by_scores ([g61p0, g61p3] : List (Rule (edge g61))).get 20 9 11 (by decide) (PortOrder.turn_middle (D:=edge g61) (E:=edge g62) (by decide) middle3 (by decide))

def site043Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site043Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site043 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-124412114" g60 12 true site043Leaves g61 11 3 site043Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=12) (by exact @boundg61)
    (RootSlack.without_certificate g61 3 g66 ([0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg66))

def g71 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (13,12), (14,12), (15,12)]

def g72 : Edges 12 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0)]

def g73 : Edges 11 := [(1,0), (1,2), (2,3), (4,3), (5,3), (7,6), (7,8), (9,6), (10,0)]

theorem boundg73 : Universal (edge g73) 11 :=
  combine_pieces g73 g59 g40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6]).get
    10 4 (by exact @boundg59) (by exact @boundg40) (by decide) (by decide)

def g72p6 : Rule (edge g72) :=
  labelled_rule g72 g3 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg73) (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 22 :=
  by_window ([g72p6] : List (Rule (edge g72))).get 22 0 11 (by decide) (by decide)

def site044Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site044Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site044 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-125423846" g71 12 true site044Leaves g72 11 6 site044Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=11) (by exact @boundg72)
    (RootSlack.without_certificate g72 6 g73 ([0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg73))

def g74 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (13,12), (14,12), (15,12)]

def g75 : Edges 12 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0)]

noncomputable def middle4grade : Fin 12 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g75) 21 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g75) middle4grade 21 9 10 {0}
    [(1,0,false,0), (6,0,false,0), (11,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g75) (edge g2) middle4grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g76 : Edges 11 := [(1,0), (1,2), (2,3), (4,3), (5,3), (7,6), (8,7), (9,6), (10,0)]

theorem boundg76 : Universal (edge g76) 11 :=
  combine_pieces g76 g59 g54 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6]).get
    10 4 (by exact @boundg59) (by exact @boundg54) (by decide) (by decide)

def g75p6 : Rule (edge g75) :=
  labelled_rule g75 g3 g76 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg76) (by decide) (by decide)

def g77 : Edges 11 := [(0,1), (1,2), (3,2), (4,2), (5,6), (7,6), (8,7), (9,6)]

def g78 : Edges 5 := [(0,1), (1,2), (3,2), (4,2)]

def g79 : Edges 6 := [(0,1), (2,1), (3,2), (4,1)]

theorem boundg78 : Universal (edge g78) 7 :=
  LeafCertificates.relabel g78 PortPilot.g64 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def g80 : Edges 5 := [(0,1), (2,1), (3,2), (4,1)]

theorem boundg80 : Universal (edge g80) 7 :=
  LeafCertificates.relabel g80 g78 ([3, 2, 1, 0, 4]).get false (by decide) (by decide) (by exact @boundg78) (by decide)

theorem boundg79 : Universal (edge g79) 7 :=
  combine_pieces g79 g80 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    7 1 (by exact @boundg80) (by exact @boundg2) (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 12 :=
  combine_pieces g77 g78 g79 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    7 7 (by exact @boundg78) (by exact @boundg79) (by decide) (by decide)

def g75p0 : Rule (edge g75) :=
  labelled_rule g75 g77 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg77) (by exact @boundg3) (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 21 :=
  ScoreSeed.by_scores ([g75p6, g75p0] : List (Rule (edge g75))).get 21 9 10 (by decide) middle4

def site045Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site045Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site045 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-125423854" g74 12 true site045Leaves g75 11 6 site045Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=21) (C:=11) (by exact @boundg75)
    (RootSlack.without_certificate g75 6 g76 ([0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg76))

def g81 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (13,12), (14,12), (15,12)]

def g82 : Edges 12 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0)]

def g83 : Edges 11 := [(1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,9), (8,7), (10,0)]

def g84 : Edges 7 := [(1,0), (2,1), (2,3), (2,5), (4,3), (6,0)]

def g85 : Edges 4 := [(0,1), (0,3), (2,1)]

theorem boundg85 : Universal (edge g85) 4 :=
  LeafCertificates.relabel g85 g40 ([1, 0, 3, 2]).get false (by decide) (by decide) (by exact @boundg40) (by decide)

def g84p1 : Rule (edge g84) :=
  labelled_rule g84 g85 g57 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1)]).get
    4 2 (by exact @boundg85) (by exact @boundg57) (by decide) (by decide)

def g86 : Edges 6 := [(1,0), (2,1), (2,4), (5,0)]

def g87 : Edges 5 := [(1,0), (2,1), (2,3), (4,0)]

theorem boundg87 : Universal (edge g87) 5 :=
  PortSmall.certified g87 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 2, 3, 4]).get, ([2, 0, 3, 4, 1]).get, ([3, 2, 1, 4, 0]).get, ([0, 2, 1, 4, 3]).get, ([1, 3, 0, 2, 4]).get, ([1, 4, 2, 3, 0]).get, ([2, 1, 0, 3, 4]).get] (by decide) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 6 :=
  combine_pieces g86 g87 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4]).get
    5 1 (by exact @boundg87) (by exact @boundg2) (by decide) (by decide)

def g84p3 : Rule (edge g84) :=
  labelled_rule g84 g86 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg86) (by exact @boundg3) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 8 :=
  by_window ([g84p1, g84p3] : List (Rule (edge g84))).get 8 4 0 (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 12 :=
  combine_pieces g83 g53 g84 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg53) (by exact @boundg84) (by decide) (by decide)

def g82p1 : Rule (edge g82) :=
  labelled_rule g82 g3 g83 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg3) (by exact @boundg83) (by decide) (by decide)

def g82p6 : Rule (edge g82) :=
  labelled_rule g82 g85 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6)]).get
    4 10 (by exact @boundg85) (by exact @boundg59) (by decide) (by decide)

theorem boundg82 : Universal (edge g82) 20 :=
  by_window ([g82p1, g82p6] : List (Rule (edge g82))).get 20 0 10 (by decide) (by decide)

def site046Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site046Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site046 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-125423870" g81 12 true site046Leaves g82 11 1 site046Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=12) (by exact @boundg82)
    (RootSlack.without_certificate g82 1 g83 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg83))

def g88 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (13,12), (14,12), (15,12)]

def g89 : Edges 12 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0)]

def g90 : Edges 6 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg90 : Universal (edge g90) 8 :=
  combine_pieces g90 g64 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    8 1 (by exact @boundg64) (by exact @boundg2) (by decide) (by decide)

noncomputable def a0roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 6 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 6)⟩, .inr ⟨(true,false),(1 : Fin 6)⟩, .inr ⟨(true,false),(2 : Fin 6)⟩, .inr ⟨(true,false),(3 : Fin 6)⟩, .inr ⟨(true,false),(4 : Fin 6)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 6)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g89) :=
  PortOrder.labelled g89 (PortOrder.four 0 4 6 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests g3 g40 g90 g3) (PortOrder.four_bounds g3 g40 g90 g3 (by exact @boundg3) (by exact @boundg40) (by exact @boundg90) (by exact @boundg3))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g89.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g40 g90 g3) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g89))).get ([a0] : List (PortOrder.Rule (edge g89))).get 22 11 (by decide) (by decide) (by decide)

def g91 : Edges 11 := [(1,0), (1,2), (3,2), (3,4), (3,5), (7,6), (7,8), (9,6), (10,0)]

def g92 : Edges 7 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0)]

theorem boundg92 : Universal (edge g92) 12 :=
  LeafCertificates.relabel g92 g16 ([1, 0, 3, 4, 5, 6, 2]).get true (by decide) (by decide) (by exact @boundg16) (by decide)

theorem boundg91 : Universal (edge g91) 12 :=
  combine_pieces g91 g92 g40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6]).get
    12 4 (by exact @boundg92) (by exact @boundg40) (by decide) (by decide)

def site047Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site047Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site047 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-125423974" g88 12 true site047Leaves g89 11 6 site047Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=12) (by exact @boundg89)
    (RootSlack.without_certificate g89 6 g91 ([0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg91))

def g93 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (13,12), (14,12), (15,12)]

def g94 : Edges 12 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0)]

noncomputable def a1roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 6 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 6)⟩, .inr ⟨(true,false),(1 : Fin 6)⟩, .inr ⟨(true,false),(2 : Fin 6)⟩, .inr ⟨(true,false),(3 : Fin 6)⟩, .inr ⟨(true,false),(4 : Fin 6)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 6)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g94) :=
  PortOrder.labelled g94 (PortOrder.four 0 4 6 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests g3 g54 g90 g3) (PortOrder.four_bounds g3 g54 g90 g3 (by exact @boundg3) (by exact @boundg54) (by exact @boundg90) (by exact @boundg3))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g94.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g54 g90 g3) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg94 : Universal (edge g94) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g94))).get ([a1] : List (PortOrder.Rule (edge g94))).get 22 11 (by decide) (by decide) (by decide)

def g95 : Edges 11 := [(1,0), (1,2), (3,2), (3,4), (3,5), (7,6), (8,7), (9,6), (10,0)]

theorem boundg95 : Universal (edge g95) 12 :=
  combine_pieces g95 g92 g54 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6]).get
    12 4 (by exact @boundg92) (by exact @boundg54) (by decide) (by decide)

def site048Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site048Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site048 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-125423982" g93 12 true site048Leaves g94 11 6 site048Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=12) (by exact @boundg94)
    (RootSlack.without_certificate g94 6 g95 ([0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg95))

def g96 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (13,12), (14,12), (15,12)]

def g97 : Edges 12 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0)]

def g98 : Edges 11 := [(2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,9), (8,7), (10,0)]

def g99 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg99 : Universal (edge g99) 6 :=
  LeafCertificates.relabel g99 g53 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg53) (by decide)

theorem boundg98 : Universal (edge g98) 12 :=
  combine_pieces g98 g99 g84 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg99) (by exact @boundg84) (by decide) (by decide)

def g97p1 : Rule (edge g97) :=
  labelled_rule g97 g3 g98 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg3) (by exact @boundg98) (by decide) (by decide)

noncomputable def a2roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 6 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 6)⟩, .inr ⟨(true,false),(1 : Fin 6)⟩, .inr ⟨(true,false),(2 : Fin 6)⟩, .inr ⟨(true,false),(3 : Fin 6)⟩, .inr ⟨(true,false),(4 : Fin 6)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 6)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g97) :=
  PortOrder.labelled g97 (PortOrder.four 4 0 6 0) (PortOrder.four 4 0 8 0) (PortOrder.four 10 0 8 0)
    (PortOrder.forests g85 g3 g90 g3) (PortOrder.four_bounds g85 g3 g90 g3 (by exact @boundg85) (by exact @boundg3) (by exact @boundg90) (by exact @boundg3))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g97.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g85 g3 g90 g3) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg97 : Universal (edge g97) 22 :=
  PortOrder.by_crossing ([g97p1] : List (Rule (edge g97))).get ([a2] : List (PortOrder.Rule (edge g97))).get 22 11 (by decide) (by decide) (by decide)

def site049Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site049Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site049 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-125423998" g96 12 true site049Leaves g97 11 1 site049Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=12) (by exact @boundg97)
    (RootSlack.without_certificate g97 1 g98 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg98))

def g100 : Edges 16 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,14), (9,15), (10,9), (11,10), (12,10), (13,10)]

def g101 : Edges 12 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (9,11)]

def g102 : Edges 5 := []

def g103 : Edges 6 := [(0,1), (3,0), (3,4), (3,5)]

theorem boundg102 : Universal (edge g102) 5 :=
  linear g102 ([0, 1, 2, 3, 4]).get (by decide) (by decide)

theorem boundg103 : Universal (edge g103) 7 :=
  LeafCertificates.relabel g103 g79 ([2, 3, 5, 1, 0, 4]).get true (by decide) (by decide) (by exact @boundg79) (by decide)

def g101p2 : Rule (edge g101) :=
  labelled_rule g101 g102 g103 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 7 (by exact @boundg102) (by exact @boundg103) (by decide) (by decide)

def g104 : Edges 11 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2)]

def g105 : Edges 9 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2)]

def g105p2 : Rule (edge g105) :=
  labelled_rule g105 g102 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg102) (by exact @boundg70) (by decide) (by decide)

def g106 : Edges 8 := [(1,2), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g107 : Edges 7 := [(0,1), (2,0), (3,0), (4,0), (5,0), (6,0)]

def g107p0 : Rule (edge g107) :=
  labelled_rule g107 g102 g2 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg102) (by exact @boundg2) (by decide) (by decide)

theorem boundg107 : Universal (edge g107) 11 :=
  by_window ([g107p0] : List (Rule (edge g107))).get 11 5 1 (by decide) (by decide)

theorem boundg106 : Universal (edge g106) 11 :=
  combine_pieces g106 g107 g2 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 1 (by exact @boundg107) (by exact @boundg2) (by decide) (by decide)

def g105p1 : Rule (edge g105) :=
  labelled_rule g105 g106 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @boundg106) (by exact @boundg3) (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 14 :=
  by_window ([g105p2, g105p1] : List (Rule (edge g105))).get 14 5 0 (by decide) (by decide)

theorem boundg104 : Universal (edge g104) 14 :=
  combine_pieces g104 g105 g38 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    14 2 (by exact @boundg105) (by exact @boundg38) (by decide) (by decide)

def g101p9 : Rule (edge g101) :=
  labelled_rule g101 g3 g104 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg3) (by exact @boundg104) (by decide) (by decide)

def g108 : Edges 8 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g108p1 : Rule (edge g108) :=
  labelled_rule g108 g102 g38 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg102) (by exact @boundg38) (by decide) (by decide)

theorem boundg108 : Universal (edge g108) 13 :=
  by_window ([g108p1] : List (Rule (edge g108))).get 13 5 2 (by decide) (by decide)

def g101p0 : Rule (edge g101) :=
  labelled_rule g101 g33 g108 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 13 (by exact @boundg33) (by exact @boundg108) (by decide) (by decide)

theorem boundg101 : Universal (edge g101) 18 :=
  by_window ([g101p2, g101p9, g101p0] : List (Rule (edge g101))).get 18 0 7 (by decide) (by decide)

def g109 : Edges 11 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,0), (8,9), (8,10)]

def g109p2 : Rule (edge g109) :=
  labelled_rule g109 g17 g103 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg17) (by exact @boundg103) (by decide) (by decide)

def g110 : Edges 10 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2)]

def g111 : Edges 8 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2)]

def g111p2 : Rule (edge g111) :=
  labelled_rule g111 g17 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg17) (by exact @boundg70) (by decide) (by decide)

def g112 : Edges 7 := [(1,2), (3,1), (4,1), (5,1), (6,1)]

theorem boundg112 : Universal (edge g112) 9 :=
  LeafCertificates.relabel g112 PortBatch.g504 ([6, 1, 2, 0, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg504) (by decide)

def g111p1 : Rule (edge g111) :=
  labelled_rule g111 g112 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg112) (by exact @boundg3) (by decide) (by decide)

theorem boundg111 : Universal (edge g111) 12 :=
  by_window ([g111p2, g111p1] : List (Rule (edge g111))).get 12 4 0 (by decide) (by decide)

theorem boundg110 : Universal (edge g110) 12 :=
  combine_pieces g110 g111 g38 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @boundg111) (by exact @boundg38) (by decide) (by decide)

def g109p8 : Rule (edge g109) :=
  labelled_rule g109 g3 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg3) (by exact @boundg110) (by decide) (by decide)

theorem boundg109 : Universal (edge g109) 16 :=
  by_window ([g109p2, g109p8] : List (Rule (edge g109))).get 16 0 7 (by decide) (by decide)

def site050Leaves : Fin 3 ↪ Fin 16 := ⟨([11, 12, 13]).get,by decide⟩
def site050Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 10), .inl (some 11)]).get,by decide⟩

def site050 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-131296762" g100 10 true site050Leaves g101 9 4 site050Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=18) (C:=16) (by exact @boundg101)
    (RootSlack.without_certificate g101 4 g109 ([0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg109))

def g113 : Edges 16 := [(0,9), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,2), (9,10), (10,11), (10,12), (10,13), (14,0), (15,0)]

def g114 : Edges 12 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0)]

def g115 : Edges 6 := [(0,1), (0,4), (0,5), (3,0)]

theorem boundg115 : Universal (edge g115) 7 :=
  LeafCertificates.relabel g115 PortBatch.g373 ([1, 2, 5, 0, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg373) (by decide)

def g114p2 : Rule (edge g114) :=
  labelled_rule g114 g102 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 7 (by exact @boundg102) (by exact @boundg115) (by decide) (by decide)

def g116 : Edges 10 := [(1,0), (1,7), (2,1), (3,1), (4,1), (5,1), (6,1)]

def g117 : Edges 8 := [(1,0), (1,7), (2,1), (3,1), (4,1), (5,1), (6,1)]

theorem boundg117 : Universal (edge g117) 13 :=
  LeafCertificates.relabel g117 g108 ([0, 1, 3, 4, 5, 6, 7, 2]).get false (by decide) (by decide) (by exact @boundg108) (by decide)

theorem boundg116 : Universal (edge g116) 13 :=
  combine_pieces g116 g117 g38 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    13 2 (by exact @boundg117) (by exact @boundg38) (by decide) (by decide)

def g114p0 : Rule (edge g114) :=
  labelled_rule g114 g2 g116 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9)]).get
    1 13 (by exact @boundg2) (by exact @boundg116) (by decide) (by decide)

theorem boundg114 : Universal (edge g114) 18 :=
  by_window ([g114p2, g114p0] : List (Rule (edge g114))).get 18 1 7 (by decide) (by decide)

def g118 : Edges 11 := [(0,1), (0,9), (0,10), (2,1), (2,7), (3,2), (4,2), (5,2), (6,2), (8,0)]

def g118p2 : Rule (edge g118) :=
  labelled_rule g118 g17 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg17) (by exact @boundg115) (by decide) (by decide)

def g119 : Edges 9 := [(1,0), (1,6), (2,1), (3,1), (4,1), (5,1)]

def g120 : Edges 7 := [(1,0), (1,6), (2,1), (3,1), (4,1), (5,1)]

def g120p1 : Rule (edge g120) :=
  labelled_rule g120 g17 g38 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1)]).get
    4 2 (by exact @boundg17) (by exact @boundg38) (by decide) (by decide)

theorem boundg120 : Universal (edge g120) 11 :=
  by_window ([g120p1] : List (Rule (edge g120))).get 11 4 2 (by decide) (by decide)

theorem boundg119 : Universal (edge g119) 11 :=
  combine_pieces g119 g120 g38 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @boundg120) (by exact @boundg38) (by decide) (by decide)

def g118p0 : Rule (edge g118) :=
  labelled_rule g118 g2 g119 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8)]).get
    1 11 (by exact @boundg2) (by exact @boundg119) (by decide) (by decide)

theorem boundg118 : Universal (edge g118) 15 :=
  by_window ([g118p2, g118p0] : List (Rule (edge g118))).get 15 1 7 (by decide) (by decide)

def site051Leaves : Fin 3 ↪ Fin 16 := ⟨([11, 12, 13]).get,by decide⟩
def site051Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 10), .inl (some 11)]).get,by decide⟩

def site051 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-131299267" g113 10 false site051Leaves g114 9 3 site051Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=18) (C:=15) (by exact @boundg114)
    (RootSlack.without_certificate g114 3 g118 ([0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg118))

def g121 : Edges 16 := [(0,1), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,1), (8,7), (9,7), (10,7), (11,12), (13,0), (14,0), (15,0)]

def g122 : Edges 12 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0)]

def g123 : Edges 3 := []

def g124 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7)]

theorem boundg123 : Universal (edge g123) 3 :=
  LeafCertificates.relabel g123 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g125 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

def g126 : Edges 2 := [(0,1)]

theorem boundg125 : Universal (edge g125) 9 :=
  LeafCertificates.relabel g125 PortBatch.g290 ([5, 1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

theorem boundg126 : Universal (edge g126) 2 :=
  LeafCertificates.relabel g126 g57 ([1, 0]).get false (by decide) (by decide) (by exact @boundg57) (by decide)

theorem boundg124 : Universal (edge g124) 9 :=
  combine_pieces g124 g125 g126 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    9 2 (by exact @boundg125) (by exact @boundg126) (by decide) (by decide)

def g122p0 : Rule (edge g122) :=
  labelled_rule g122 g123 g124 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    3 9 (by exact @boundg123) (by exact @boundg124) (by decide) (by decide)

def g127 : Edges 11 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0)]

def g127p0 : Rule (edge g127) :=
  labelled_rule g127 g38 g124 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 9 (by exact @boundg38) (by exact @boundg124) (by decide) (by decide)

def g128 : Edges 6 := [(0,1), (0,2), (2,3), (4,0), (5,0)]

theorem boundg128 : Universal (edge g128) 7 :=
  LeafCertificates.relabel g128 PortBatch.g116 ([1, 2, 0, 5, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

def g127p2 : Rule (edge g127) :=
  labelled_rule g127 g17 g128 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg17) (by exact @boundg128) (by decide) (by decide)

def g129 : Edges 10 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0)]

def g130 : Edges 5 := [(0,1), (0,2), (2,3), (4,0)]

theorem boundg130 : Universal (edge g130) 5 :=
  LeafCertificates.relabel g130 PortPilot.g20 ([1, 2, 0, 4, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

def g129p2 : Rule (edge g129) :=
  labelled_rule g129 g17 g130 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @boundg17) (by exact @boundg130) (by decide) (by decide)

def g129p0 : Rule (edge g129) :=
  labelled_rule g129 g2 g124 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 9 (by exact @boundg2) (by exact @boundg124) (by decide) (by decide)

theorem boundg129 : Universal (edge g129) 13 :=
  by_window ([g129p2, g129p0] : List (Rule (edge g129))).get 13 1 5 (by decide) (by decide)

def g127p9 : Rule (edge g127) :=
  labelled_rule g127 g3 g129 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 13 (by exact @boundg3) (by exact @boundg129) (by decide) (by decide)

theorem boundg127 : Universal (edge g127) 15 :=
  by_window ([g127p0, g127p2, g127p9] : List (Rule (edge g127))).get 15 0 7 (by decide) (by decide)

def g122p9 : Rule (edge g122) :=
  labelled_rule g122 g3 g127 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg3) (by exact @boundg127) (by decide) (by decide)

theorem boundg122 : Universal (edge g122) 18 :=
  by_window ([g122p0, g122p9] : List (Rule (edge g122))).get 18 0 9 (by decide) (by decide)

def site052Leaves : Fin 3 ↪ Fin 16 := ⟨([8, 9, 10]).get,by decide⟩
def site052Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site052 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-131459831" g121 7 true site052Leaves g122 1 9 site052Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=18) (C:=15) (by exact @boundg122)
    (RootSlack.without_certificate g122 9 g127 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 9, 10]).get
      (by decide) (by decide) (by exact @boundg127))

def g131 : Edges 16 := [(0,1), (0,6), (0,11), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,12), (11,13), (11,14), (15,0)]

def g132 : Edges 12 := [(0,11), (1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7)]

def g133 : Edges 12 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,0)]

noncomputable def middle5grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g133) 21 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g133) middle5grade 21 8 11 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (4,2,true,0), (5,2,true,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g133) (edge g2) middle5grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g134 : Edges 11 := [(0,10), (1,0), (5,0), (5,6), (7,6), (8,6), (9,6)]

def g135 : Edges 8 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3)]

theorem boundg135 : Universal (edge g135) 12 :=
  LeafCertificates.relabel g135 PortBatch.g364 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg364) (by decide)

theorem boundg134 : Universal (edge g134) 12 :=
  combine_pieces g134 g135 g123 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 3 (by exact @boundg135) (by exact @boundg123) (by decide) (by decide)

def g132p2 : Rule (edge g132) :=
  labelled_rule g132 g134 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg134) (by exact @boundg3) (by decide) (by decide)

def g136 : Edges 11 := [(0,10), (2,1), (3,1), (4,1), (5,0), (5,6), (7,6), (8,6), (9,6)]

def g137 : Edges 7 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,2)]

def g138 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg137 : Universal (edge g137) 11 :=
  LeafCertificates.relabel g137 PortBatch.g623 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg623) (by decide)

theorem boundg138 : Universal (edge g138) 6 :=
  LeafCertificates.relabel g138 g99 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg99) (by decide)

theorem boundg136 : Universal (edge g136) 13 :=
  combine_pieces g136 g137 g138 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 6 (by exact @boundg137) (by exact @boundg138) (by decide) (by decide)

def g132p1 : Rule (edge g132) :=
  labelled_rule g132 g3 g136 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg136) (by decide) (by decide)

theorem boundg132 : Universal (edge g132) 21 :=
  ScoreSeed.by_scores ([g132p2, g132p1] : List (Rule (edge g132))).get 21 9 12 (by decide) (PortOrder.turn_middle (D:=edge g132) (E:=edge g133) (by decide) middle5 (by decide))

def site053Leaves : Fin 3 ↪ Fin 16 := ⟨([12, 13, 14]).get,by decide⟩
def site053Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 11)]).get,by decide⟩

def site053 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-132377373" g131 11 false site053Leaves g132 0 1 site053Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=21) (C:=13) (by exact @boundg132)
    (RootSlack.without_certificate g132 1 g136 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg136))

end SumnerLocal.ThreeArmBounds.Pivot.ForkSavingsGroup2
