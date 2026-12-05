import Sumner_ForkSavingsLabels
import Sumner_RootSlackLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkSavingsGroup4
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (8,7), (9,8), (10,8), (11,8), (12,0), (12,13), (14,13), (14,15)]

def g1 : Edges 12 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (8,0), (8,9), (10,9), (10,11)]

def g2 : Edges 0 := []

def g3 : Edges 11 := [(0,1), (2,1), (3,2), (6,1), (7,0), (7,8), (9,8), (9,10)]

theorem boundg2 : Universal (edge g2) 0 :=
  LeafCertificates.relabel g2 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g4 : Edges 9 := [(0,1), (2,1), (3,2), (4,1), (5,0), (5,6), (7,6), (7,8)]

def g5 : Edges 2 := []

def g6 : Edges 4 := [(0,1), (2,1), (2,3)]

def g7 : Edges 4 := [(1,0), (2,1), (3,0)]

theorem boundg6 : Universal (edge g6) 4 :=
  LeafCertificates.relabel g6 PortBatch.g8 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem boundg7 : Universal (edge g7) 4 :=
  LeafCertificates.relabel g7 PortPilot.g29 ([1, 0, 3, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g4p0 : Rule (edge g4) :=
  labelled_rule g4 g6 g7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g8 : Edges 8 := [(0,1), (2,1), (3,2), (4,1), (5,0), (5,6)]

def g9 : Edges 7 := [(0,1), (2,1), (3,2), (4,1), (5,0), (5,6)]

def g10 : Edges 1 := []

def g11 : Edges 2 := [(0,1)]

theorem boundg11 : Universal (edge g11) 2 :=
  LeafCertificates.relabel g11 PortPilot.g5 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g9p0 : Rule (edge g9) :=
  labelled_rule g9 g11 g7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg11) (by exact @boundg7) (by decide) (by decide)

def g12 : Edges 6 := [(0,1), (2,1), (3,2), (4,0), (4,5)]

def g13 : Edges 3 := [(1,0), (2,1)]

theorem boundg13 : Universal (edge g13) 3 :=
  LeafCertificates.relabel g13 PortPilot.g22 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g12p0 : Rule (edge g12) :=
  labelled_rule g12 g11 g13 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg11) (by exact @boundg13) (by decide) (by decide)

def g14 : Edges 4 := [(0,1), (2,0), (2,3)]

theorem boundg10 : Universal (edge g10) 1 :=
  LeafCertificates.relabel g10 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

theorem boundg14 : Universal (edge g14) 4 :=
  LeafCertificates.relabel g14 g7 ([1, 2, 0, 3]).get true (by decide) (by decide) (by exact @boundg7) (by decide)

def g12p2 : Rule (edge g12) :=
  labelled_rule g12 g10 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg10) (by exact @boundg14) (by decide) (by decide)

def g15 : Edges 5 := [(0,1), (2,1), (3,0), (3,4)]

theorem boundg15 : Universal (edge g15) 5 :=
  PortSmall.certified g15 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 4, 2, 3]).get, ([0, 2, 1, 3, 4]).get, ([2, 3, 0, 1, 4]).get, ([2, 0, 3, 1, 4]).get, ([0, 3, 2, 4, 1]).get, ([1, 2, 0, 3, 4]).get, ([1, 3, 2, 0, 4]).get] (by decide) (by decide) (by decide)

def g12p3 : Rule (edge g12) :=
  labelled_rule g12 g2 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg2) (by exact @boundg15) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 6 :=
  by_window ([g12p0, g12p2, g12p3] : List (Rule (edge g12))).get 6 0 3 (by decide) (by decide)

def g9p4 : Rule (edge g9) :=
  labelled_rule g9 g2 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg2) (by exact @boundg12) (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 8 :=
  by_window ([g9p0, g9p4] : List (Rule (edge g9))).get 8 0 4 (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 8 :=
  combine_pieces g8 g9 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    8 1 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

def g4p7 : Rule (edge g4) :=
  labelled_rule g4 g2 g8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 8 (by exact @boundg2) (by exact @boundg8) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 12 :=
  by_window ([g4p0, g4p7] : List (Rule (edge g4))).get 12 0 4 (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 2 :=
  LeafCertificates.relabel g5 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg3 : Universal (edge g3) 12 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

def g1p4 : Rule (edge g1) :=
  labelled_rule g1 g2 g3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg2) (by exact @boundg3) (by decide) (by decide)

def g16 : Edges 7 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0)]

def g17 : Edges 6 := [(1,0), (2,1), (5,0)]

theorem boundg17 : Universal (edge g17) 6 :=
  LeafCertificates.relabel g17 PortBatch.g111 ([0, 2, 5, 3, 4, 1]).get true (by decide) (by decide) (by exact @PortBatch.boundg111) (by decide)

def g16p3 : Rule (edge g16) :=
  labelled_rule g16 g2 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg2) (by exact @boundg17) (by decide) (by decide)

def g18 : Edges 3 := [(0,1), (0,2)]

def g19 : Edges 3 := [(1,0), (2,0)]

theorem boundg18 : Universal (edge g18) 4 :=
  LeafCertificates.relabel g18 PortPilot.g36 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg19 : Universal (edge g19) 4 :=
  LeafCertificates.relabel g19 g18 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg18) (by decide)

def g16p2 : Rule (edge g16) :=
  labelled_rule g16 g18 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2)]).get
    4 4 (by exact @boundg18) (by exact @boundg19) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 10 :=
  by_window ([g16p3, g16p2] : List (Rule (edge g16))).get 10 0 4 (by decide) (by decide)

def g1p0 : Rule (edge g1) :=
  labelled_rule g1 g6 g16 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 10 (by exact @boundg6) (by exact @boundg16) (by decide) (by decide)

def g20 : Edges 4 := [(1,0), (1,2), (1,3)]

def g21 : Edges 7 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6)]

theorem boundg20 : Universal (edge g20) 6 :=
  LeafCertificates.relabel g20 PortPilot.g40 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g22 : Edges 2 := [(1,0)]

theorem boundg22 : Universal (edge g22) 2 :=
  LeafCertificates.relabel g22 g11 ([1, 0]).get false (by decide) (by decide) (by exact @boundg11) (by decide)

def g21p0 : Rule (edge g21) :=
  labelled_rule g21 g6 g22 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg6) (by exact @boundg22) (by decide) (by decide)

def g23 : Edges 6 := [(0,1), (2,1), (3,0), (4,5)]

theorem boundg23 : Universal (edge g23) 6 :=
  LeafCertificates.relabel g23 PortPilot.g82 ([0, 1, 2, 3, 5, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg82) (by decide)

def g21p4 : Rule (edge g21) :=
  labelled_rule g21 g23 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    6 0 (by exact @boundg23) (by exact @boundg2) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 8 :=
  by_window ([g21p0, g21p4] : List (Rule (edge g21))).get 8 4 0 (by decide) (by decide)

def g1p2 : Rule (edge g1) :=
  labelled_rule g1 g20 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 8 (by exact @boundg20) (by exact @boundg21) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 16 :=
  by_window ([g1p4, g1p0, g1p2] : List (Rule (edge g1))).get 16 0 8 (by decide) (by decide)

def site072Leaves : Fin 3 ↪ Fin 16 := ⟨([9, 10, 11]).get,by decide⟩
def site072Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site072 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-206673202" g0 8 true site072Leaves g1 7 4 site072Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=16) (C:=12) (by exact @boundg1)
    (RootSlack.without_certificate g1 4 g3 ([0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg3))

def g24 : Edges 16 := [(1,0), (1,2), (1,7), (3,2), (4,3), (4,5), (4,6), (7,8), (8,9), (8,10), (8,11), (12,0), (12,13), (14,13), (14,15)]

def g25 : Edges 12 := [(0,1), (0,8), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10)]

def g26 : Edges 11 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (8,7), (8,9), (10,9)]

def g27 : Edges 7 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0)]

def g28 : Edges 4 := [(1,0), (1,2), (3,2)]

def g29 : Edges 6 := [(1,2), (3,2), (4,2), (5,0)]

theorem boundg29 : Universal (edge g29) 6 :=
  LeafCertificates.relabel g29 PortPilot.g39 ([5, 2, 1, 3, 4, 0]).get true (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

def g27p1 : Rule (edge g27) :=
  labelled_rule g27 g2 g29 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg2) (by exact @boundg29) (by decide) (by decide)

def g27p2 : Rule (edge g27) :=
  labelled_rule g27 g19 g19 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2]).get
    4 4 (by exact @boundg19) (by exact @boundg19) (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 10 :=
  by_window ([g27p1, g27p2] : List (Rule (edge g27))).get 10 0 4 (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 4 :=
  LeafCertificates.relabel g28 g6 ([3, 2, 1, 0]).get false (by decide) (by decide) (by exact @boundg6) (by decide)

theorem boundg26 : Universal (edge g26) 11 :=
  combine_pieces g26 g27 g28 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @boundg27) (by exact @boundg28) (by decide) (by decide)

def g25p0 : Rule (edge g25) :=
  labelled_rule g25 g2 g26 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg2) (by exact @boundg26) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 22 :=
  by_window ([g25p0] : List (Rule (edge g25))).get 22 0 11 (by decide) (by decide)

def site073Leaves : Fin 3 ↪ Fin 16 := ⟨([9, 10, 11]).get,by decide⟩
def site073Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site073 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-206675212" g24 8 false site073Leaves g25 7 0 site073Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=11) (by exact @boundg25)
    (RootSlack.without_certificate g25 0 g26 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg26))

def g30 : Edges 16 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (8,10), (12,11), (13,12), (14,12), (15,12)]

def g31 : Edges 12 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (8,10)]

def g32 : Edges 11 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9)]

def g33 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]

def g34 : Edges 6 := [(0,5), (2,1), (2,3), (2,4)]

theorem boundg33 : Universal (edge g33) 8 :=
  LeafCertificates.relabel g33 PortBatch.g84 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg34 : Universal (edge g34) 6 :=
  LeafCertificates.relabel g34 g29 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg29) (by decide)

theorem boundg32 : Universal (edge g32) 11 :=
  combine_pieces g32 g33 g34 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 6 (by exact @boundg33) (by exact @boundg34) (by decide) (by decide)

def g31p1 : Rule (edge g31) :=
  labelled_rule g31 g32 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg32) (by exact @boundg2) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 22 :=
  by_window ([g31p1] : List (Rule (edge g31))).get 22 11 0 (by decide) (by decide)

def g35 : Edges 11 := [(0,1), (0,10), (3,2), (4,2), (5,2), (6,1), (7,6), (7,8), (7,9)]

def g36 : Edges 7 := [(0,1), (0,6), (2,1), (3,2), (3,4), (3,5)]

def g37 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg36 : Universal (edge g36) 10 :=
  LeafCertificates.relabel g36 g27 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg27) (by decide)

theorem boundg37 : Universal (edge g37) 6 :=
  LeafCertificates.relabel g37 g20 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg20) (by decide)

theorem boundg35 : Universal (edge g35) 13 :=
  combine_pieces g35 g36 g37 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg36) (by exact @boundg37) (by decide) (by decide)

def site074Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site074Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site074 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-214539662" g30 12 true site074Leaves g31 11 2 site074Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=13) (by exact @boundg31)
    (RootSlack.without_certificate g31 2 g35 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg35))

def g38 : Edges 16 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (8,9), (8,10), (12,11), (13,12), (14,12), (15,12)]

def g39 : Edges 12 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (8,9), (8,10)]

def g40 : Edges 11 := [(0,1), (0,10), (2,1), (6,1), (7,6), (7,8), (7,9)]

def g41 : Edges 8 := [(0,1), (0,7), (2,1), (3,1), (4,3), (4,5), (4,6)]

def g42 : Edges 3 := []

def g43 : Edges 7 := [(0,6), (3,2), (3,4), (3,5)]

theorem boundg43 : Universal (edge g43) 7 :=
  LeafCertificates.relabel g43 PortBatch.g918 ([1, 6, 3, 2, 4, 5, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg918) (by decide)

def g41p1 : Rule (edge g41) :=
  labelled_rule g41 g43 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg43) (by exact @boundg2) (by decide) (by decide)

def g44 : Edges 4 := [(0,1), (0,3), (2,1)]

theorem boundg44 : Universal (edge g44) 4 :=
  LeafCertificates.relabel g44 g28 ([1, 2, 3, 0]).get false (by decide) (by decide) (by exact @boundg28) (by decide)

def g41p3 : Rule (edge g41) :=
  labelled_rule g41 g18 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3)]).get
    4 4 (by exact @boundg18) (by exact @boundg44) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 11 :=
  by_window ([g41p1, g41p3] : List (Rule (edge g41))).get 11 4 0 (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 3 :=
  LeafCertificates.relabel g42 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg40 : Universal (edge g40) 11 :=
  combine_pieces g40 g41 g42 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg41) (by exact @boundg42) (by decide) (by decide)

def g39p3 : Rule (edge g39) :=
  labelled_rule g39 g2 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg2) (by exact @boundg40) (by decide) (by decide)

def g45 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg45 : Universal (edge g45) 6 :=
  LeafCertificates.relabel g45 g37 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg37) (by decide)

def g39p2 : Rule (edge g39) :=
  labelled_rule g39 g45 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 10 (by exact @boundg45) (by exact @boundg36) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 20 :=
  by_window ([g39p3, g39p2] : List (Rule (edge g39))).get 20 0 10 (by decide) (by decide)

def site075Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site075Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site075 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-214539684" g38 12 true site075Leaves g39 11 3 site075Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=11) (by exact @boundg39)
    (RootSlack.without_certificate g39 3 g40 ([0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg40))

def g46 : Edges 16 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (9,8), (10,8), (12,11), (13,12), (14,12), (15,12)]

def g47 : Edges 12 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (9,8), (10,8)]

def g48 : Edges 11 := [(0,1), (0,10), (2,1), (6,1), (7,6), (8,7), (9,7)]

def g49 : Edges 8 := [(0,1), (0,7), (2,1), (3,1), (4,3), (5,4), (6,4)]

def g50 : Edges 7 := [(0,6), (3,2), (4,3), (5,3)]

def g51 : Edges 4 := [(1,0), (2,1), (3,1)]

def g52 : Edges 3 := [(0,2)]

theorem boundg51 : Universal (edge g51) 5 :=
  LeafCertificates.relabel g51 PortPilot.g16 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

theorem boundg52 : Universal (edge g52) 3 :=
  LeafCertificates.relabel g52 PortBatch.g117 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

theorem boundg50 : Universal (edge g50) 7 :=
  combine_pieces g50 g51 g52 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2]).get
    5 3 (by exact @boundg51) (by exact @boundg52) (by decide) (by decide)

def g49p1 : Rule (edge g49) :=
  labelled_rule g49 g50 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg50) (by exact @boundg2) (by decide) (by decide)

def g49p3 : Rule (edge g49) :=
  labelled_rule g49 g19 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3)]).get
    4 4 (by exact @boundg19) (by exact @boundg44) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 11 :=
  by_window ([g49p1, g49p3] : List (Rule (edge g49))).get 11 4 0 (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 11 :=
  combine_pieces g48 g49 g42 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg49) (by exact @boundg42) (by decide) (by decide)

def g47p3 : Rule (edge g47) :=
  labelled_rule g47 g2 g48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg2) (by exact @boundg48) (by decide) (by decide)

def g53 : Edges 7 := [(0,1), (0,6), (2,1), (3,2), (4,3), (5,3)]

def g54 : Edges 6 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg54 : Universal (edge g54) 6 :=
  LeafCertificates.relabel g54 PortBatch.g306 ([4, 0, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

def g53p0 : Rule (edge g53) :=
  labelled_rule g53 g2 g54 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg2) (by exact @boundg54) (by decide) (by decide)

def g53p3 : Rule (edge g53) :=
  labelled_rule g53 g5 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3)]).get
    2 4 (by exact @boundg5) (by exact @boundg44) (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 8 :=
  by_window ([g53p0, g53p3] : List (Rule (edge g53))).get 8 0 4 (by decide) (by decide)

def g47p2 : Rule (edge g47) :=
  labelled_rule g47 g45 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 8 (by exact @boundg45) (by exact @boundg53) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 17 :=
  by_window ([g47p3, g47p2] : List (Rule (edge g47))).get 17 0 8 (by decide) (by decide)

def site076Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site076Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site076 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-214539697" g46 12 true site076Leaves g47 11 3 site076Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=17) (C:=11) (by exact @boundg47)
    (RootSlack.without_certificate g47 3 g48 ([0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg48))

def g55 : Edges 16 := [(0,1), (0,13), (0,14), (0,15), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2), (9,0), (10,9), (11,9), (12,9)]

def g56 : Edges 12 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2)]

def g57 : Edges 4 := []

def g58 : Edges 7 := [(0,1), (0,4), (0,5), (0,6)]

theorem boundg57 : Universal (edge g57) 4 :=
  LeafCertificates.relabel g57 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg58 : Universal (edge g58) 8 :=
  LeafCertificates.relabel g58 PortBatch.g802 ([0, 1, 5, 6, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg802) (by decide)

def g56p2 : Rule (edge g56) :=
  labelled_rule g56 g57 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @boundg57) (by exact @boundg58) (by decide) (by decide)

def g59 : Edges 11 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1), (7,1)]

def g60 : Edges 8 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1), (7,1)]

def g60p1 : Rule (edge g60) :=
  labelled_rule g60 g57 g42 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg57) (by exact @boundg42) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 13 :=
  by_window ([g60p1] : List (Rule (edge g60))).get 13 4 3 (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 13 :=
  combine_pieces g59 g60 g42 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    13 3 (by exact @boundg60) (by exact @boundg42) (by decide) (by decide)

def g56p0 : Rule (edge g56) :=
  labelled_rule g56 g2 g59 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg2) (by exact @boundg59) (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 17 :=
  by_window ([g56p2, g56p0] : List (Rule (edge g56))).get 17 0 8 (by decide) (by decide)

def g61 : Edges 11 := [(0,1), (0,8), (0,9), (0,10), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2)]

def g62 : Edges 10 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1)]

def g63 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1)]

def g63p1 : Rule (edge g63) :=
  labelled_rule g63 g42 g42 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    3 3 (by exact @boundg42) (by exact @boundg42) (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 11 :=
  by_window ([g63p1] : List (Rule (edge g63))).get 11 3 3 (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 11 :=
  combine_pieces g62 g63 g42 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    11 3 (by exact @boundg63) (by exact @boundg42) (by decide) (by decide)

def g61p0 : Rule (edge g61) :=
  labelled_rule g61 g2 g62 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg2) (by exact @boundg62) (by decide) (by decide)

def g61p2 : Rule (edge g61) :=
  labelled_rule g61 g42 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 8 (by exact @boundg42) (by exact @boundg58) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 16 :=
  by_window ([g61p0, g61p2] : List (Rule (edge g61))).get 16 0 8 (by decide) (by decide)

def site077Leaves : Fin 3 ↪ Fin 16 := ⟨([10, 11, 12]).get,by decide⟩
def site077Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site077 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-224002106" g55 9 true site077Leaves g56 0 5 site077Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=17) (C:=16) (by exact @boundg56)
    (RootSlack.without_certificate g56 5 g61 ([0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg61))

def g64 : Edges 16 := [(0,1), (0,13), (0,14), (0,15), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (10,9), (11,9), (12,9)]

def g65 : Edges 12 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2)]

def g66 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g67 : Edges 8 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g68 : Edges 5 := []

theorem boundg68 : Universal (edge g68) 5 :=
  linear g68 ([0, 1, 2, 3, 4]).get (by decide) (by decide)

def g67p1 : Rule (edge g67) :=
  labelled_rule g67 g68 g5 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg68) (by exact @boundg5) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 13 :=
  by_window ([g67p1] : List (Rule (edge g67))).get 13 5 2 (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 13 :=
  combine_pieces g66 g67 g42 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    13 3 (by exact @boundg67) (by exact @boundg42) (by decide) (by decide)

def g65p0 : Rule (edge g65) :=
  labelled_rule g65 g2 g66 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg2) (by exact @boundg66) (by decide) (by decide)

def g69 : Edges 6 := [(0,1), (0,3), (0,4), (0,5)]

theorem boundg69 : Universal (edge g69) 8 :=
  LeafCertificates.relabel g69 PortBatch.g618 ([1, 0, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg618) (by decide)

def g65p2 : Rule (edge g65) :=
  labelled_rule g65 g68 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 8 (by exact @boundg68) (by exact @boundg69) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 18 :=
  by_window ([g65p0, g65p2] : List (Rule (edge g65))).get 18 0 8 (by decide) (by decide)

def g70 : Edges 11 := [(0,1), (0,8), (0,9), (0,10), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2)]

def g71 : Edges 10 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1)]

def g72 : Edges 7 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1)]

def g72p1 : Rule (edge g72) :=
  labelled_rule g72 g57 g5 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg57) (by exact @boundg5) (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 11 :=
  by_window ([g72p1] : List (Rule (edge g72))).get 11 4 2 (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 11 :=
  combine_pieces g71 g72 g42 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    11 3 (by exact @boundg72) (by exact @boundg42) (by decide) (by decide)

def g70p0 : Rule (edge g70) :=
  labelled_rule g70 g2 g71 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg2) (by exact @boundg71) (by decide) (by decide)

def g70p2 : Rule (edge g70) :=
  labelled_rule g70 g57 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @boundg57) (by exact @boundg69) (by decide) (by decide)

theorem boundg70 : Universal (edge g70) 16 :=
  by_window ([g70p0, g70p2] : List (Rule (edge g70))).get 16 0 8 (by decide) (by decide)

def site078Leaves : Fin 3 ↪ Fin 16 := ⟨([10, 11, 12]).get,by decide⟩
def site078Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site078 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-224002110" g64 9 true site078Leaves g65 0 4 site078Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=18) (C:=16) (by exact @boundg65)
    (RootSlack.without_certificate g65 4 g70 ([0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg70))

def g73 : Edges 16 := [(0,1), (0,13), (0,14), (0,15), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (10,9), (11,9), (12,9)]

def g74 : Edges 12 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2)]

def g75 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g76 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g77 : Edges 6 := []

theorem boundg77 : Universal (edge g77) 6 :=
  LeafCertificates.relabel g77 PortBatch.g640 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg640) (by decide)

def g76p1 : Rule (edge g76) :=
  labelled_rule g76 g77 g10 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg77) (by exact @boundg10) (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 13 :=
  by_window ([g76p1] : List (Rule (edge g76))).get 13 6 1 (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 13 :=
  combine_pieces g75 g76 g42 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    13 3 (by exact @boundg76) (by exact @boundg42) (by decide) (by decide)

def g74p0 : Rule (edge g74) :=
  labelled_rule g74 g2 g75 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg2) (by exact @boundg75) (by decide) (by decide)

def g78 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

theorem boundg78 : Universal (edge g78) 8 :=
  LeafCertificates.relabel g78 g33 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg33) (by decide)

def g74p2 : Rule (edge g74) :=
  labelled_rule g74 g77 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 8 (by exact @boundg77) (by exact @boundg78) (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 19 :=
  by_window ([g74p0, g74p2] : List (Rule (edge g74))).get 19 0 8 (by decide) (by decide)

def g79 : Edges 11 := [(0,1), (0,8), (0,9), (0,10), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2)]

def g80 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1)]

def g81 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1)]

def g81p1 : Rule (edge g81) :=
  labelled_rule g81 g68 g10 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg68) (by exact @boundg10) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 11 :=
  by_window ([g81p1] : List (Rule (edge g81))).get 11 5 1 (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 11 :=
  combine_pieces g80 g81 g42 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    11 3 (by exact @boundg81) (by exact @boundg42) (by decide) (by decide)

def g79p0 : Rule (edge g79) :=
  labelled_rule g79 g2 g80 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg2) (by exact @boundg80) (by decide) (by decide)

def g79p2 : Rule (edge g79) :=
  labelled_rule g79 g68 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 8 (by exact @boundg68) (by exact @boundg78) (by decide) (by decide)

theorem boundg79 : Universal (edge g79) 16 :=
  by_window ([g79p0, g79p2] : List (Rule (edge g79))).get 16 0 8 (by decide) (by decide)

def site079Leaves : Fin 3 ↪ Fin 16 := ⟨([10, 11, 12]).get,by decide⟩
def site079Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site079 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-224002114" g73 9 true site079Leaves g74 0 3 site079Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=19) (C:=16) (by exact @boundg74)
    (RootSlack.without_certificate g74 3 g79 ([0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg79))

def g82 : Edges 16 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (14,12), (15,12)]

def g83 : Edges 12 := [(0,1), (0,7), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (8,9), (8,10), (8,11)]

def g84 : Edges 8 := [(0,1), (0,3), (3,4), (4,5), (4,6), (4,7)]

def g85 : Edges 7 := [(0,1), (0,2), (2,3), (3,4), (3,5), (3,6)]

def g85p3 : Rule (edge g85) :=
  labelled_rule g85 g18 g42 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    4 3 (by exact @boundg18) (by exact @boundg42) (by decide) (by decide)

def g85p2 : Rule (edge g85) :=
  labelled_rule g85 g11 g45 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    2 6 (by exact @boundg11) (by exact @boundg45) (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 10 :=
  by_window ([g85p3, g85p2] : List (Rule (edge g85))).get 10 2 3 (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 10 :=
  combine_pieces g84 g85 g10 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 1 (by exact @boundg85) (by exact @boundg10) (by decide) (by decide)

def g83p2 : Rule (edge g83) :=
  labelled_rule g83 g84 g42 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg84) (by exact @boundg42) (by decide) (by decide)

def g86 : Edges 11 := [(0,1), (0,6), (1,2), (2,4), (2,5), (3,2), (6,7), (7,8), (7,9), (7,10)]

def g86p2 : Rule (edge g86) :=
  labelled_rule g86 g84 g5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @boundg84) (by exact @boundg5) (by decide) (by decide)

def g87 : Edges 10 := [(0,1), (0,6), (1,2), (2,4), (2,5), (3,2), (6,7), (7,8), (7,9)]

def g88 : Edges 7 := [(0,1), (0,3), (3,4), (4,5), (4,6)]

def g89 : Edges 6 := [(0,1), (0,2), (2,3), (3,4), (3,5)]

def g90 : Edges 5 := [(1,2), (2,3), (2,4)]

theorem boundg90 : Universal (edge g90) 5 :=
  LeafCertificates.relabel g90 PortBatch.g350 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

def g89p0 : Rule (edge g89) :=
  labelled_rule g89 g2 g90 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg2) (by exact @boundg90) (by decide) (by decide)

def g89p2 : Rule (edge g89) :=
  labelled_rule g89 g11 g18 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    2 4 (by exact @boundg11) (by exact @boundg18) (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 8 :=
  by_window ([g89p0, g89p2] : List (Rule (edge g89))).get 8 0 4 (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 8 :=
  combine_pieces g88 g89 g10 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg89) (by exact @boundg10) (by decide) (by decide)

def g87p2 : Rule (edge g87) :=
  labelled_rule g87 g88 g5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg88) (by exact @boundg5) (by decide) (by decide)

def g91 : Edges 9 := [(0,1), (0,5), (1,2), (2,4), (3,2), (5,6), (6,7), (6,8)]

def g92 : Edges 5 := [(0,1), (1,2), (2,3), (2,4)]

def g93 : Edges 3 := [(0,2), (1,0)]

theorem boundg92 : Universal (edge g92) 6 :=
  LeafCertificates.relabel g92 PortBatch.g245 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg93 : Universal (edge g93) 3 :=
  LeafCertificates.relabel g93 g13 ([1, 2, 0]).get false (by decide) (by decide) (by exact @boundg13) (by decide)

def g91p1 : Rule (edge g91) :=
  labelled_rule g91 g92 g93 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 3 (by exact @boundg92) (by exact @boundg93) (by decide) (by decide)

def g91p2 : Rule (edge g91) :=
  labelled_rule g91 g88 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg88) (by exact @boundg10) (by decide) (by decide)

def g94 : Edges 5 := [(0,1), (1,2), (2,4), (3,2)]

theorem boundg94 : Universal (edge g94) 5 :=
  LeafCertificates.relabel g94 PortPilot.g20 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

def g91p5 : Rule (edge g91) :=
  labelled_rule g91 g94 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    5 4 (by exact @boundg94) (by exact @boundg18) (by decide) (by decide)

def g95 : Edges 6 := [(0,1), (0,5), (1,2), (2,4), (3,2)]

def g96 : Edges 5 := [(0,1), (1,3), (2,1)]

theorem boundg96 : Universal (edge g96) 5 :=
  LeafCertificates.relabel g96 g90 ([3, 2, 4, 1, 0]).get true (by decide) (by decide) (by exact @boundg90) (by decide)

def g95p0 : Rule (edge g95) :=
  labelled_rule g95 g2 g96 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg2) (by exact @boundg96) (by decide) (by decide)

def g95p1 : Rule (edge g95) :=
  labelled_rule g95 g11 g93 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1]).get
    2 3 (by exact @boundg11) (by exact @boundg93) (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 7 :=
  by_window ([g95p0, g95p1] : List (Rule (edge g95))).get 7 0 3 (by decide) (by decide)

def g91p6 : Rule (edge g91) :=
  labelled_rule g91 g95 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    7 2 (by exact @boundg95) (by exact @boundg5) (by decide) (by decide)

def g97 : Edges 8 := [(0,1), (0,5), (1,2), (2,4), (3,2), (5,6), (6,7)]

def g98 : Edges 4 := [(0,1), (1,2), (2,3)]

theorem boundg98 : Universal (edge g98) 4 :=
  LeafCertificates.relabel g98 PortPilot.g12 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

def g97p1 : Rule (edge g97) :=
  labelled_rule g97 g98 g93 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg98) (by exact @boundg93) (by decide) (by decide)

def g99 : Edges 6 := [(0,1), (0,3), (3,4), (4,5)]

def g100 : Edges 5 := [(0,1), (0,2), (2,3), (3,4)]

theorem boundg100 : Universal (edge g100) 5 :=
  PortSmall.certified g100 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 2, 3, 4]).get, ([0, 4, 1, 2, 3]).get, ([1, 2, 3, 4, 0]).get, ([3, 4, 1, 2, 0]).get] (by decide) (by decide) (by decide)

theorem boundg99 : Universal (edge g99) 6 :=
  combine_pieces g99 g100 g10 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg100) (by exact @boundg10) (by decide) (by decide)

def g97p2 : Rule (edge g97) :=
  labelled_rule g97 g99 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg99) (by exact @boundg10) (by decide) (by decide)

theorem boundg97 : Universal (edge g97) 9 :=
  by_window ([g97p1, g97p2] : List (Rule (edge g97))).get 9 4 1 (by decide) (by decide)

def g91p7 : Rule (edge g91) :=
  labelled_rule g91 g97 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7]).get
    9 0 (by exact @boundg97) (by exact @boundg2) (by decide) (by decide)

theorem boundg91 : Universal (edge g91) 10 :=
  by_window ([g91p1, g91p2, g91p5, g91p6, g91p7] : List (Rule (edge g91))).get 10 5 0 (by decide) (by decide)

def g87p4 : Rule (edge g87) :=
  labelled_rule g87 g91 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg91) (by exact @boundg2) (by decide) (by decide)

def g101 : Edges 4 := [(0,2), (0,3), (1,0)]

theorem boundg101 : Universal (edge g101) 5 :=
  LeafCertificates.relabel g101 g51 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg51) (by decide)

def g87p1 : Rule (edge g87) :=
  labelled_rule g87 g92 g101 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 5 (by exact @boundg92) (by exact @boundg101) (by decide) (by decide)

def g102 : Edges 6 := [(0,1), (1,2), (2,4), (2,5), (3,2)]

theorem boundg102 : Universal (edge g102) 7 :=
  LeafCertificates.relabel g102 PortBatch.g116 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

def g87p6 : Rule (edge g87) :=
  labelled_rule g87 g102 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    7 4 (by exact @boundg102) (by exact @boundg18) (by decide) (by decide)

theorem boundg87 : Universal (edge g87) 12 :=
  by_window ([g87p2, g87p4, g87p1, g87p6] : List (Rule (edge g87))).get 12 6 0 (by decide) (by decide)

def g86p8 : Rule (edge g86) :=
  labelled_rule g86 g87 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9]).get
    12 0 (by exact @boundg87) (by exact @boundg2) (by decide) (by decide)

def g103 : Edges 6 := [(0,1), (1,2), (2,3), (2,4), (2,5)]

theorem boundg103 : Universal (edge g103) 8 :=
  LeafCertificates.relabel g103 PortBatch.g119 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

def g86p1 : Rule (edge g86) :=
  labelled_rule g86 g103 g101 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @boundg103) (by exact @boundg101) (by decide) (by decide)

def g86p6 : Rule (edge g86) :=
  labelled_rule g86 g102 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    7 6 (by exact @boundg102) (by exact @boundg45) (by decide) (by decide)

def g104 : Edges 7 := [(0,1), (0,6), (1,2), (2,4), (2,5), (3,2)]

def g105 : Edges 4 := [(0,1), (0,3)]

theorem boundg105 : Universal (edge g105) 4 :=
  LeafCertificates.relabel g105 PortBatch.g550 ([1, 2, 0, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

def g104p2 : Rule (edge g104) :=
  labelled_rule g104 g105 g5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3]).get
    4 2 (by exact @boundg105) (by exact @boundg5) (by decide) (by decide)

def g104p1 : Rule (edge g104) :=
  labelled_rule g104 g11 g101 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1]).get
    2 5 (by exact @boundg11) (by exact @boundg101) (by decide) (by decide)

theorem boundg104 : Universal (edge g104) 9 :=
  by_window ([g104p2, g104p1] : List (Rule (edge g104))).get 9 2 2 (by decide) (by decide)

def g86p7 : Rule (edge g86) :=
  labelled_rule g86 g104 g42 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    9 3 (by exact @boundg104) (by exact @boundg42) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 14 :=
  by_window ([g86p2, g86p8, g86p1, g86p6, g86p7] : List (Rule (edge g86))).get 14 7 0 (by decide) (by decide)

def g83p4 : Rule (edge g83) :=
  labelled_rule g83 g86 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg86) (by exact @boundg2) (by decide) (by decide)

def g106 : Edges 5 := [(0,2), (0,3), (0,4), (1,0)]

theorem boundg106 : Universal (edge g106) 7 :=
  LeafCertificates.relabel g106 PortPilot.g3 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

def g83p1 : Rule (edge g83) :=
  labelled_rule g83 g103 g106 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 7 (by exact @boundg103) (by exact @boundg106) (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 17 :=
  by_window ([g83p2, g83p4, g83p1] : List (Rule (edge g83))).get 17 8 0 (by decide) (by decide)

def g107 : Edges 11 := [(0,1), (1,3), (1,4), (1,5), (2,1), (6,7), (7,8), (7,9), (7,10)]

theorem boundg107 : Universal (edge g107) 13 :=
  LeafCertificates.relabel g107 PortBatch.g485 ([5, 6, 7, 8, 9, 10, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg485) (by decide)

def site080Leaves : Fin 3 ↪ Fin 16 := ⟨([9, 10, 11]).get,by decide⟩
def site080Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site080 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-224298410" g82 8 false site080Leaves g83 7 0 site080Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=17) (C:=13) (by exact @boundg83)
    (RootSlack.without_certificate g83 0 g107 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg107))

def g108 : Edges 12 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11)]

def g109 : Edges 8 := [(1,0), (3,0), (3,4), (4,5), (4,6), (4,7)]

def g110 : Edges 7 := [(1,0), (2,0), (2,3), (3,4), (3,5), (3,6)]

def g111 : Edges 6 := [(1,0), (2,3), (2,4), (2,5)]

theorem boundg111 : Universal (edge g111) 6 :=
  LeafCertificates.relabel g111 g34 ([5, 0, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @boundg34) (by decide)

def g110p2 : Rule (edge g110) :=
  labelled_rule g110 g2 g111 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg2) (by exact @boundg111) (by decide) (by decide)

def g110p3 : Rule (edge g110) :=
  labelled_rule g110 g19 g42 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    4 3 (by exact @boundg19) (by exact @boundg42) (by decide) (by decide)

theorem boundg110 : Universal (edge g110) 10 :=
  by_window ([g110p2, g110p3] : List (Rule (edge g110))).get 10 0 3 (by decide) (by decide)

theorem boundg109 : Universal (edge g109) 10 :=
  combine_pieces g109 g110 g10 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 1 (by exact @boundg110) (by exact @boundg10) (by decide) (by decide)

def g108p2 : Rule (edge g108) :=
  labelled_rule g108 g42 g109 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @boundg42) (by exact @boundg109) (by decide) (by decide)

def g112 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10)]

def g113 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2)]

theorem boundg113 : Universal (edge g113) 9 :=
  LeafCertificates.relabel g113 PortBatch.g114 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

theorem boundg112 : Universal (edge g112) 13 :=
  combine_pieces g112 g113 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg113) (by exact @boundg45) (by decide) (by decide)

def g108p7 : Rule (edge g108) :=
  labelled_rule g108 g2 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg2) (by exact @boundg112) (by decide) (by decide)

def g114 : Edges 5 := [(0,1), (2,0), (3,0), (4,0)]

def g115 : Edges 6 := [(1,0), (1,2), (2,3), (2,4), (2,5)]

theorem boundg114 : Universal (edge g114) 7 :=
  LeafCertificates.relabel g114 g106 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg106) (by decide)

def g115p2 : Rule (edge g115) :=
  labelled_rule g115 g22 g42 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    2 3 (by exact @boundg22) (by exact @boundg42) (by decide) (by decide)

def g116 : Edges 5 := [(1,2), (1,3), (1,4)]

theorem boundg116 : Universal (edge g116) 6 :=
  LeafCertificates.relabel g116 PortBatch.g446 ([0, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

def g115p1 : Rule (edge g115) :=
  labelled_rule g115 g2 g116 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 6 (by exact @boundg2) (by exact @boundg116) (by decide) (by decide)

theorem boundg115 : Universal (edge g115) 8 :=
  by_window ([g115p2, g115p1] : List (Rule (edge g115))).get 8 0 3 (by decide) (by decide)

def g108p1 : Rule (edge g108) :=
  labelled_rule g108 g114 g115 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    7 8 (by exact @boundg114) (by exact @boundg115) (by decide) (by decide)

theorem boundg108 : Universal (edge g108) 17 :=
  by_window ([g108p2, g108p7, g108p1] : List (Rule (edge g108))).get 17 0 8 (by decide) (by decide)

def g117 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,0), (6,7), (7,8), (7,9), (7,10)]

def g118 : Edges 10 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,7), (6,8), (6,9)]

def g119 : Edges 6 := [(1,0), (2,1), (2,3), (4,2), (5,2)]

theorem boundg119 : Universal (edge g119) 7 :=
  LeafCertificates.relabel g119 g102 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg102) (by decide)

theorem boundg118 : Universal (edge g118) 11 :=
  combine_pieces g118 g45 g119 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 7 (by exact @boundg45) (by exact @boundg119) (by decide) (by decide)

def g117p6 : Rule (edge g117) :=
  labelled_rule g117 g2 g118 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg2) (by exact @boundg118) (by decide) (by decide)

def g120 : Edges 4 := [(0,1), (2,0), (3,0)]

theorem boundg120 : Universal (edge g120) 5 :=
  LeafCertificates.relabel g120 g101 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg101) (by decide)

def g117p1 : Rule (edge g117) :=
  labelled_rule g117 g120 g115 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 8 (by exact @boundg120) (by exact @boundg115) (by decide) (by decide)

theorem boundg117 : Universal (edge g117) 16 :=
  by_window ([g117p6, g117p1] : List (Rule (edge g117))).get 16 0 8 (by decide) (by decide)

def site081Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site081Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site081 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-224298410" g82 12 true site081Leaves g108 7 4 site081Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=17) (C:=16) (by exact @boundg108)
    (RootSlack.without_certificate g108 4 g117 ([0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg117))

def g121 : Edges 16 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (13,12), (14,12), (15,12)]

def g122 : Edges 12 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8)]

noncomputable def middle0grade : Fin 12 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g122) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g122) middle0grade 19 8 9 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (5,2,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g122) (edge g10) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g123 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0)]

def g124 : Edges 8 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0)]

def g125 : Edges 4 := [(1,0), (3,0)]

theorem boundg125 : Universal (edge g125) 4 :=
  LeafCertificates.relabel g125 g105 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg105) (by decide)

def g124p2 : Rule (edge g124) :=
  labelled_rule g124 g42 g125 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3)]).get
    3 4 (by exact @boundg42) (by exact @boundg125) (by decide) (by decide)

def g124p1 : Rule (edge g124) :=
  labelled_rule g124 g114 g22 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1)]).get
    7 2 (by exact @boundg114) (by exact @boundg22) (by decide) (by decide)

theorem boundg124 : Universal (edge g124) 11 :=
  by_window ([g124p2, g124p1] : List (Rule (edge g124))).get 11 3 2 (by decide) (by decide)

theorem boundg123 : Universal (edge g123) 11 :=
  combine_pieces g123 g124 g42 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    11 3 (by exact @boundg124) (by exact @boundg42) (by decide) (by decide)

def g122p8 : Rule (edge g122) :=
  labelled_rule g122 g123 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg123) (by exact @boundg2) (by decide) (by decide)

def g126 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (8,7), (9,7), (10,7)]

theorem boundg126 : Universal (edge g126) 13 :=
  combine_pieces g126 g113 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg113) (by exact @boundg37) (by decide) (by decide)

def g122p7 : Rule (edge g122) :=
  labelled_rule g122 g2 g126 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg2) (by exact @boundg126) (by decide) (by decide)

def g127 : Edges 6 := [(1,0), (1,2), (3,2), (4,2), (5,2)]

theorem boundg127 : Universal (edge g127) 10 :=
  LeafCertificates.relabel g127 PortBatch.g546 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg546) (by decide)

def g122p1 : Rule (edge g122) :=
  labelled_rule g122 g114 g127 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    7 10 (by exact @boundg114) (by exact @boundg127) (by decide) (by decide)

def g128 : Edges 8 := [(1,0), (3,0), (3,4), (5,4), (6,4), (7,4)]

def g129 : Edges 7 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3)]

theorem boundg129 : Universal (edge g129) 12 :=
  LeafCertificates.relabel g129 PortBatch.g613 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg613) (by decide)

theorem boundg128 : Universal (edge g128) 12 :=
  combine_pieces g128 g129 g10 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 1 (by exact @boundg129) (by exact @boundg10) (by decide) (by decide)

def g122p2 : Rule (edge g122) :=
  labelled_rule g122 g42 g128 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 12 (by exact @boundg42) (by exact @boundg128) (by decide) (by decide)

theorem boundg122 : Universal (edge g122) 19 :=
  ScoreSeed.by_scores ([g122p8, g122p7, g122p1, g122p2] : List (Rule (edge g122))).get 19 8 9 (by decide) middle0

def g130 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8)]

def g131 : Edges 10 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (8,7), (9,7)]

theorem boundg131 : Universal (edge g131) 11 :=
  combine_pieces g131 g113 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    9 4 (by exact @boundg113) (by exact @boundg19) (by decide) (by decide)

def g130p7 : Rule (edge g130) :=
  labelled_rule g130 g2 g131 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg2) (by exact @boundg131) (by decide) (by decide)

def g132 : Edges 5 := [(1,0), (1,2), (3,2), (4,2)]

theorem boundg132 : Universal (edge g132) 8 :=
  LeafCertificates.relabel g132 PortBatch.g33 ([3, 2, 1, 0, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

def g130p1 : Rule (edge g130) :=
  labelled_rule g130 g114 g132 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    7 8 (by exact @boundg114) (by exact @boundg132) (by decide) (by decide)

def g133 : Edges 7 := [(1,0), (3,0), (3,4), (5,4), (6,4)]

def g134 : Edges 6 := [(1,0), (2,0), (2,3), (4,3), (5,3)]

def g135 : Edges 5 := [(1,0), (3,2), (4,2)]

theorem boundg135 : Universal (edge g135) 5 :=
  LeafCertificates.relabel g135 PortPilot.g35 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg35) (by decide)

def g134p2 : Rule (edge g134) :=
  labelled_rule g134 g2 g135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg2) (by exact @boundg135) (by decide) (by decide)

theorem boundg134 : Universal (edge g134) 10 :=
  by_window ([g134p2] : List (Rule (edge g134))).get 10 0 5 (by decide) (by decide)

theorem boundg133 : Universal (edge g133) 10 :=
  combine_pieces g133 g134 g10 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 1 (by exact @boundg134) (by exact @boundg10) (by decide) (by decide)

def g130p2 : Rule (edge g130) :=
  labelled_rule g130 g42 g133 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @boundg42) (by exact @boundg133) (by decide) (by decide)

theorem boundg130 : Universal (edge g130) 17 :=
  by_window ([g130p7, g130p1, g130p2] : List (Rule (edge g130))).get 17 0 8 (by decide) (by decide)

def site082Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site082Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site082 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-224298422" g121 12 true site082Leaves g122 7 9 site082Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=19) (C:=17) (by exact @boundg122)
    (RootSlack.without_certificate g122 9 g130 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 9, 10]).get
      (by decide) (by decide) (by exact @boundg130))

def g136 : Edges 16 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (14,12), (15,12)]

def g137 : Edges 12 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (8,11)]

def g137p2 : Rule (edge g137) :=
  labelled_rule g137 g85 g57 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 4 (by exact @boundg85) (by exact @boundg57) (by decide) (by decide)

def g138 : Edges 11 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10)]

def g138p2 : Rule (edge g138) :=
  labelled_rule g138 g89 g57 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg89) (by exact @boundg57) (by decide) (by decide)

def g138p1 : Rule (edge g138) :=
  labelled_rule g138 g92 g78 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 8 (by exact @boundg92) (by exact @boundg78) (by decide) (by decide)

def g139 : Edges 8 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6)]

def g139p2 : Rule (edge g139) :=
  labelled_rule g139 g18 g57 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2]).get
    4 4 (by exact @boundg18) (by exact @boundg57) (by decide) (by decide)

def g139p1 : Rule (edge g139) :=
  labelled_rule g139 g11 g78 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1]).get
    2 8 (by exact @boundg11) (by exact @boundg78) (by decide) (by decide)

theorem boundg139 : Universal (edge g139) 12 :=
  by_window ([g139p2, g139p1] : List (Rule (edge g139))).get 12 2 4 (by decide) (by decide)

def g138p8 : Rule (edge g138) :=
  labelled_rule g138 g139 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    12 2 (by exact @boundg139) (by exact @boundg5) (by decide) (by decide)

theorem boundg138 : Universal (edge g138) 16 :=
  by_window ([g138p2, g138p1, g138p8] : List (Rule (edge g138))).get 16 6 2 (by decide) (by decide)

def g137p9 : Rule (edge g137) :=
  labelled_rule g137 g138 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10]).get
    16 0 (by exact @boundg138) (by exact @boundg2) (by decide) (by decide)

def g137p1 : Rule (edge g137) :=
  labelled_rule g137 g103 g78 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 8 (by exact @boundg103) (by exact @boundg78) (by decide) (by decide)

def g137p8 : Rule (edge g137) :=
  labelled_rule g137 g139 g42 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    12 3 (by exact @boundg139) (by exact @boundg42) (by decide) (by decide)

theorem boundg137 : Universal (edge g137) 19 :=
  by_window ([g137p2, g137p9, g137p1, g137p8] : List (Rule (edge g137))).get 19 8 0 (by decide) (by decide)

def g140 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,7), (7,8), (7,9), (7,10)]

def g141 : Edges 6 := [(0,1), (1,2), (1,3), (1,4), (1,5)]

def g142 : Edges 5 := [(0,1), (1,2), (1,3), (1,4)]

theorem boundg141 : Universal (edge g141) 9 :=
  LeafCertificates.relabel g141 PortBatch.g290 ([5, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

theorem boundg142 : Universal (edge g142) 7 :=
  LeafCertificates.relabel g142 g114 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg114) (by decide)

theorem boundg140 : Universal (edge g140) 13 :=
  combine_pieces g140 g141 g142 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 7 (by exact @boundg141) (by exact @boundg142) (by decide) (by decide)

def site083Leaves : Fin 3 ↪ Fin 16 := ⟨([9, 10, 11]).get,by decide⟩
def site083Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site083 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-224298446" g136 8 false site083Leaves g137 7 0 site083Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=19) (C:=13) (by exact @boundg137)
    (RootSlack.without_certificate g137 0 g140 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg140))

def g143 : Edges 12 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11)]

def g144 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10)]

def g145 : Edges 7 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2)]

theorem boundg145 : Universal (edge g145) 10 :=
  LeafCertificates.relabel g145 PortBatch.g298 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg298) (by decide)

theorem boundg144 : Universal (edge g144) 13 :=
  combine_pieces g144 g145 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 6 (by exact @boundg145) (by exact @boundg45) (by decide) (by decide)

def g143p7 : Rule (edge g143) :=
  labelled_rule g143 g2 g144 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg2) (by exact @boundg144) (by decide) (by decide)

def g143p2 : Rule (edge g143) :=
  labelled_rule g143 g57 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 10 (by exact @boundg57) (by exact @boundg110) (by decide) (by decide)

def g146 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

theorem boundg146 : Universal (edge g146) 8 :=
  LeafCertificates.relabel g146 g78 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg78) (by decide)

def g143p1 : Rule (edge g143) :=
  labelled_rule g143 g146 g115 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    8 8 (by exact @boundg146) (by exact @boundg115) (by decide) (by decide)

theorem boundg143 : Universal (edge g143) 18 :=
  by_window ([g143p7, g143p2, g143p1] : List (Rule (edge g143))).get 18 0 8 (by decide) (by decide)

def g147 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (7,8), (7,9), (7,10)]

def g148 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9)]

def g149 : Edges 6 := [(1,0), (2,1), (3,2), (4,2), (5,2)]

theorem boundg149 : Universal (edge g149) 8 :=
  LeafCertificates.relabel g149 g103 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg103) (by decide)

theorem boundg148 : Universal (edge g148) 12 :=
  combine_pieces g148 g149 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 6 (by exact @boundg149) (by exact @boundg45) (by decide) (by decide)

def g147p6 : Rule (edge g147) :=
  labelled_rule g147 g2 g148 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg2) (by exact @boundg148) (by decide) (by decide)

def g147p1 : Rule (edge g147) :=
  labelled_rule g147 g37 g115 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 8 (by exact @boundg37) (by exact @boundg115) (by decide) (by decide)

def g147p2 : Rule (edge g147) :=
  labelled_rule g147 g42 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @boundg42) (by exact @boundg110) (by decide) (by decide)

theorem boundg147 : Universal (edge g147) 16 :=
  by_window ([g147p6, g147p1, g147p2] : List (Rule (edge g147))).get 16 0 8 (by decide) (by decide)

def site084Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site084Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site084 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-224298446" g136 12 true site084Leaves g143 7 3 site084Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=18) (C:=16) (by exact @boundg143)
    (RootSlack.without_certificate g143 3 g147 ([0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg147))

def g150 : Edges 16 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (13,12), (14,12), (15,12)]

def g151 : Edges 12 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8)]

def g152 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (8,7), (9,7), (10,7)]

theorem boundg152 : Universal (edge g152) 13 :=
  combine_pieces g152 g145 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 6 (by exact @boundg145) (by exact @boundg37) (by decide) (by decide)

def g151p7 : Rule (edge g151) :=
  labelled_rule g151 g2 g152 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg2) (by exact @boundg152) (by decide) (by decide)

def g151p1 : Rule (edge g151) :=
  labelled_rule g151 g146 g127 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    8 10 (by exact @boundg146) (by exact @boundg127) (by decide) (by decide)

def g151p2 : Rule (edge g151) :=
  labelled_rule g151 g57 g129 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 12 (by exact @boundg57) (by exact @boundg129) (by decide) (by decide)

theorem boundg151 : Universal (edge g151) 20 :=
  by_window ([g151p7, g151p1, g151p2] : List (Rule (edge g151))).get 20 0 10 (by decide) (by decide)

def g153 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7)]

def g154 : Edges 11 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10)]

noncomputable def middle1grade : Fin 11 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g154) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g154) middle1grade 18 8 9 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g154) (edge g10) middle1grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g155 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,0)]

def g156 : Edges 7 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,0)]

theorem boundg156 : Universal (edge g156) 10 :=
  LeafCertificates.relabel g156 g85 ([0, 2, 3, 4, 5, 6, 1]).get true (by decide) (by decide) (by exact @boundg85) (by decide)

theorem boundg155 : Universal (edge g155) 10 :=
  combine_pieces g155 g156 g42 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @boundg156) (by exact @boundg42) (by decide) (by decide)

def g153p7 : Rule (edge g153) :=
  labelled_rule g153 g155 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg155) (by exact @boundg2) (by decide) (by decide)

def g157 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6)]

theorem boundg157 : Universal (edge g157) 12 :=
  combine_pieces g157 g149 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 6 (by exact @boundg149) (by exact @boundg37) (by decide) (by decide)

def g153p6 : Rule (edge g153) :=
  labelled_rule g153 g2 g157 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg2) (by exact @boundg157) (by decide) (by decide)

def g153p1 : Rule (edge g153) :=
  labelled_rule g153 g37 g127 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 10 (by exact @boundg37) (by exact @boundg127) (by decide) (by decide)

theorem boundg153 : Universal (edge g153) 18 :=
  ScoreSeed.by_scores ([g153p7, g153p6, g153p1] : List (Rule (edge g153))).get 18 8 9 (by decide) (PortOrder.turn_middle (D:=edge g153) (E:=edge g154) (by decide) middle1 (by decide))

def site085Leaves : Fin 3 ↪ Fin 16 := ⟨([13, 14, 15]).get,by decide⟩
def site085Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inr 1, .inr 2]).get,by decide⟩

def site085 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-224298458" g150 12 true site085Leaves g151 7 3 site085Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=18) (by exact @boundg151)
    (RootSlack.without_certificate g151 3 g153 ([0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg153))

def g158 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (10,9), (11,9), (12,9), (13,0), (13,14), (13,15)]

def g159 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (9,10), (9,11)]

def g160 : Edges 7 := [(0,1), (0,2), (0,3), (4,5), (4,6)]

theorem boundg160 : Universal (edge g160) 8 :=
  LeafCertificates.relabel g160 PortBatch.g655 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

noncomputable def a0roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 7 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g159) :=
  PortOrder.labelled g159 (PortOrder.four 0 3 7 0) (PortOrder.four 0 3 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests g2 g42 g160 g2) (PortOrder.four_bounds g2 g42 g160 g2 (by exact @boundg2) (by exact @boundg42) (by exact @boundg160) (by exact @boundg2))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g159.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g42 g160 g2) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg159 : Universal (edge g159) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g159))).get ([a0] : List (PortOrder.Rule (edge g159))).get 22 11 (by decide) (by decide) (by decide)

def g161 : Edges 11 := [(4,0), (4,5), (4,6), (4,7), (8,0), (8,9), (8,10)]

def g162 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7)]

theorem boundg162 : Universal (edge g162) 14 :=
  LeafCertificates.relabel g162 PortBatch.g634 ([2, 3, 4, 5, 6, 1, 0, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg634) (by decide)

theorem boundg161 : Universal (edge g161) 14 :=
  combine_pieces g161 g162 g42 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 3 (by exact @boundg162) (by exact @boundg42) (by decide) (by decide)

def site086Leaves : Fin 3 ↪ Fin 16 := ⟨([10, 11, 12]).get,by decide⟩
def site086Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site086 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-226807520" g158 9 true site086Leaves g159 0 1 site086Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=22) (C:=14) (by exact @boundg159)
    (RootSlack.without_certificate g159 1 g161 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg161))

def g163 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (10,9), (11,9), (12,9), (13,0), (14,13), (15,13)]

def g164 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (10,9), (11,9)]

def g165 : Edges 12 := [(0,1), (0,5), (0,9), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (9,10), (9,11)]

noncomputable def middle2grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g165) 21 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g165) middle2grade 21 8 11 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g165) (edge g10) middle2grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g166 : Edges 11 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (9,8), (10,8)]

def g167 : Edges 7 := [(0,1), (0,2), (0,3), (5,4), (6,4)]

theorem boundg167 : Universal (edge g167) 8 :=
  LeafCertificates.relabel g167 PortBatch.g652 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem boundg166 : Universal (edge g166) 12 :=
  combine_pieces g166 g45 g167 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg45) (by exact @boundg167) (by decide) (by decide)

def g164p0 : Rule (edge g164) :=
  labelled_rule g164 g166 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg166) (by exact @boundg2) (by decide) (by decide)

def g168 : Edges 11 := [(4,0), (4,5), (4,6), (4,7), (8,0), (9,8), (10,8)]

def g169 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5)]

noncomputable def middle3grade : Fin 8 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g169) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g169) middle3grade 13 5 6 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,0,false,0), (6,5,false,0), (7,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g169) (edge g10) middle3grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g170 : Edges 7 := [(4,0), (5,4), (6,4)]

theorem boundg170 : Universal (edge g170) 7 :=
  LeafCertificates.relabel g170 PortBatch.g319 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg319) (by decide)

def g169p1 : Rule (edge g169) :=
  labelled_rule g169 g2 g170 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg2) (by exact @boundg170) (by decide) (by decide)

def g169p0 : Rule (edge g169) :=
  labelled_rule g169 g167 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg167) (by exact @boundg2) (by decide) (by decide)

theorem boundg169 : Universal (edge g169) 13 :=
  ScoreSeed.by_scores ([g169p1, g169p0] : List (Rule (edge g169))).get 13 5 6 (by decide) middle3

theorem boundg168 : Universal (edge g168) 13 :=
  combine_pieces g168 g169 g42 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 3 (by exact @boundg169) (by exact @boundg42) (by decide) (by decide)

def g164p1 : Rule (edge g164) :=
  labelled_rule g164 g2 g168 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg2) (by exact @boundg168) (by decide) (by decide)

theorem boundg164 : Universal (edge g164) 21 :=
  ScoreSeed.by_scores ([g164p0, g164p1] : List (Rule (edge g164))).get 21 9 12 (by decide) (PortOrder.turn_middle (D:=edge g164) (E:=edge g165) (by decide) middle2 (by decide))

def site087Leaves : Fin 3 ↪ Fin 16 := ⟨([10, 11, 12]).get,by decide⟩
def site087Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site087 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-226807522" g163 9 true site087Leaves g164 0 1 site087Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=21) (C:=13) (by exact @boundg164)
    (RootSlack.without_certificate g164 1 g168 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg168))

def g171 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,9), (13,0), (13,14), (13,15)]

def g172 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11)]

def g173 : Edges 12 := [(0,1), (0,5), (0,9), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (10,9), (11,9)]

noncomputable def middle4grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g173) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g173) middle4grade 20 8 11 {5}
    [(0,5,false,0), (1,0,true,0), (9,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (10,9,false,0), (11,9,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g173) (edge g10) middle4grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg10) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g174 : Edges 11 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,9), (8,10)]

def g175 : Edges 7 := [(1,0), (2,0), (3,0), (4,5), (4,6)]

theorem boundg175 : Universal (edge g175) 8 :=
  LeafCertificates.relabel g175 g167 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg167) (by decide)

theorem boundg174 : Universal (edge g174) 12 :=
  combine_pieces g174 g45 g175 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg45) (by exact @boundg175) (by decide) (by decide)

def g172p0 : Rule (edge g172) :=
  labelled_rule g172 g174 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg174) (by exact @boundg2) (by decide) (by decide)

def g176 : Edges 11 := [(4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10)]

def g177 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

def g178 : Edges 7 := [(1,0), (2,1), (3,1), (4,1)]

def g179 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg179 : Universal (edge g179) 7 :=
  LeafCertificates.relabel g179 g142 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg142) (by decide)

theorem boundg178 : Universal (edge g178) 7 :=
  combine_pieces g178 g179 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    7 2 (by exact @boundg179) (by exact @boundg5) (by decide) (by decide)

def g177p5 : Rule (edge g177) :=
  labelled_rule g177 g2 g178 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg2) (by exact @boundg178) (by decide) (by decide)

def g177p1 : Rule (edge g177) :=
  labelled_rule g177 g42 g20 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 6 (by exact @boundg42) (by exact @boundg20) (by decide) (by decide)

theorem boundg177 : Universal (edge g177) 12 :=
  by_window ([g177p5, g177p1] : List (Rule (edge g177))).get 12 0 6 (by decide) (by decide)

theorem boundg176 : Universal (edge g176) 12 :=
  combine_pieces g176 g177 g42 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 3 (by exact @boundg177) (by exact @boundg42) (by decide) (by decide)

def g172p1 : Rule (edge g172) :=
  labelled_rule g172 g2 g176 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg2) (by exact @boundg176) (by decide) (by decide)

theorem boundg172 : Universal (edge g172) 20 :=
  ScoreSeed.by_scores ([g172p0, g172p1] : List (Rule (edge g172))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g172) (E:=edge g173) (by decide) middle4 (by decide))

def site088Leaves : Fin 3 ↪ Fin 16 := ⟨([6, 7, 8]).get,by decide⟩
def site088Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site088 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-226807538" g171 5 true site088Leaves g172 0 1 site088Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=12) (by exact @boundg172)
    (RootSlack.without_certificate g172 1 g176 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg176))

def site089Leaves : Fin 3 ↪ Fin 16 := ⟨([10, 11, 12]).get,by decide⟩
def site089Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inr 1, .inr 2, .inl (some 9), .inl (some 10), .inl (some 11)]).get,by decide⟩

def site089 : ForkSavings.Site :=
  ForkSavings.siteFrom "c16-226807538" g171 9 true site089Leaves g172 0 1 site089Labels
    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)
    (by decide) (by decide) (B:=20) (C:=12) (by exact @boundg172)
    (RootSlack.without_certificate g172 1 g176 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get
      (by decide) (by decide) (by exact @boundg176))

end SumnerLocal.ThreeArmBounds.Pivot.ForkSavingsGroup4
