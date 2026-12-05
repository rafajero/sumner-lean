import Sumner_MarkedRootLink
import Sumner_SingleCatalog

namespace SumnerLocal.ThreeArmBounds.Pivot.MarkedBranches
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

private instance emptyDec (X : Type) : DecidableRel (LeafTransfer.Empty X) := fun _ _ => isFalse id

def g0 : Edges 16 := [(0,1), (0,9), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2), (9,10), (11,0), (12,0), (13,0), (14,0), (15,0)]

def g1 : Edges 14 := [(0,9), (0,10), (0,11), (0,12), (0,13), (1,0), (1,2), (2,5), (2,6), (2,7), (2,8), (3,2), (4,2)]

def g2 : Edges 9 := [(0,4), (0,5), (0,6), (0,7), (0,8), (1,0)]

def g3 : Edges 4 := []

theorem boundg2 : Universal (edge g2) 11 :=
  LeafCertificates.relabel g2 PendantCases.g668 ([1, 0, 7, 8, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg668) (by decide)

theorem boundg3 : Universal (edge g3) 4 :=
  LeafCertificates.relabel g3 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

def g1p2 : Rule (edge g1) :=
  labelled_rule g1 g2 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 4 (by exact @boundg2) (by exact @boundg3) (by decide) (by decide)

def g4 : Edges 13 := [(0,8), (0,9), (0,10), (0,11), (0,12), (1,0), (1,2), (2,5), (2,6), (2,7), (3,2), (4,2)]

def g5 : Edges 0 := []

def g6 : Edges 1 := []

theorem boundg6 : Universal (edge g6) 1 :=
  LeafCertificates.relabel g6 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 13 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g4) 21 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g4) middle0grade 21 10 14 {0}
    [(8,0,true,0), (9,0,true,0), (1,0,false,0), (2,1,true,0), (5,2,true,0), (6,2,true,0), (3,2,false,0), (4,2,false,0), (10,0,true,0), (11,0,true,0), (12,0,true,0), (7,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g4) (edge g6) middle0grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 14 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g7 : Edges 3 := []

theorem boundg7 : Universal (edge g7) 3 :=
  LeafCertificates.relabel g7 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g4p2 : Rule (edge g4) :=
  labelled_rule g4 g2 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 3 (by exact @boundg2) (by exact @boundg7) (by decide) (by decide)

def g8 : Edges 12 := [(0,7), (0,8), (0,9), (0,10), (0,11), (1,4), (1,5), (1,6), (2,1), (3,1)]

theorem boundg5 : Universal (edge g5) 0 :=
  LeafCertificates.relabel g5 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g9 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (0,5)]

def g10 : Edges 6 := [(0,3), (0,4), (0,5), (1,0), (2,0)]

theorem boundg9 : Universal (edge g9) 10 :=
  LeafCertificates.relabel g9 PendantCases.g101 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg101) (by decide)

theorem boundg10 : Universal (edge g10) 9 :=
  LeafCertificates.relabel g10 PortBatch.g379 ([1, 4, 5, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg8 : Universal (edge g8) 15 :=
  combine_pieces g8 g9 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 9 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

def g4p1 : Rule (edge g4) :=
  labelled_rule g4 g5 g8 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @boundg5) (by exact @boundg8) (by decide) (by decide)

def g11 : Edges 12 := [(0,7), (0,8), (0,9), (0,10), (0,11), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2)]

theorem boundg11 : Universal (edge g11) 18 :=
  LeafCertificates.relabel g11 PendantCases.g667 ([1, 0, 7, 10, 11, 8, 9, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg667) (by decide)

def g4p5 : Rule (edge g4) :=
  labelled_rule g4 g11 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg11) (by exact @boundg5) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 21 :=
  ScoreSeed.by_scores ([g4p2, g4p1, g4p5] : List (Rule (edge g4))).get 21 10 14 (by decide) middle0

def g1p5 : Rule (edge g1) :=
  labelled_rule g1 g4 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 0 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 25 :=
  by_window ([g1p2, g1p5] : List (Rule (edge g1))).get 25 11 0 (by decide) (by decide)

def labels0 : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

theorem case0 : Universal (PendantPivot.Growth (edge g0) 9 false 0 5) 39 := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge g0))) (p:=9) (edge g1) {0} 1 ⟨labels0,by decide⟩ rfl (by decide)
  intro V _ R law room
  exact RootBridge.one_branch (edge g1) 0 1 5 (edge g1)
    ⟨(Sum.elim (Sum.elim (fun _ => 0) ([9, 10, 11, 12, 13]).get) ([1]).get),by decide⟩ ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get,by decide⟩ rfl (by decide) (by decide)
    (by exact @boundg1) R law (by rw [Fintype.card_fin]; exact room)

def g12 : Edges 16 := [(0,1), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,10), (11,0), (12,0), (13,0), (14,0), (15,0)]

def g13 : Edges 14 := [(0,9), (0,10), (0,11), (0,12), (0,13), (1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (2,8), (3,2)]

def roottargetg13at26 : Rooting (edge g13) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0]).get,([1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

theorem targetg13at26 : Universal (edge g13) 26 := by
  intro V _ R ht size
  exact roottargetg13at26.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem witness1 : Universal (edge g13) 26 :=
  LeafCertificates.relabel g13 g13 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @targetg13at26) (by decide)

def labels1 : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

theorem case1 : Universal (PendantPivot.Growth (edge g12) 9 false 0 5) 40 := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge g12))) (p:=9) (edge g13) {0} 1 ⟨labels1,by decide⟩ rfl (by decide)
  intro V _ R law room
  exact RootBridge.one_branch (edge g13) 0 1 5 (edge g13)
    ⟨(Sum.elim (Sum.elim (fun _ => 0) ([9, 10, 11, 12, 13]).get) ([1]).get),by decide⟩ ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get,by decide⟩ rfl (by decide) (by decide)
    (by exact @witness1) R law (by rw [Fintype.card_fin]; exact room)

def g14 : Edges 16 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,10), (11,0), (12,0), (13,0), (14,0), (15,0)]

def g15 : Edges 14 := [(0,9), (0,10), (0,11), (0,12), (0,13), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8)]

def roottargetg15at26 : Rooting (edge g15) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0]).get,([1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

theorem targetg15at26 : Universal (edge g15) 26 := by
  intro V _ R ht size
  exact roottargetg15at26.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem witness2 : Universal (edge g15) 26 :=
  LeafCertificates.relabel g15 g15 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @targetg15at26) (by decide)

def labels2 : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

theorem case2 : Universal (PendantPivot.Growth (edge g14) 9 false 0 5) 40 := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge g14))) (p:=9) (edge g15) {0} 1 ⟨labels2,by decide⟩ rfl (by decide)
  intro V _ R law room
  exact RootBridge.one_branch (edge g15) 0 1 5 (edge g15)
    ⟨(Sum.elim (Sum.elim (fun _ => 0) ([9, 10, 11, 12, 13]).get) ([1]).get),by decide⟩ ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get,by decide⟩ rfl (by decide) (by decide)
    (by exact @witness2) R law (by rw [Fintype.card_fin]; exact room)

def g16 : Edges 16 := [(0,1), (0,11), (0,12), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (10,9), (13,0), (14,0), (15,0)]

def g17 : Edges 14 := [(0,1), (0,9), (0,10), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (11,0), (12,0), (13,0)]

def g18 : Edges 10 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1)]

theorem boundg18 : Universal (edge g18) 13 :=
  LeafCertificates.relabel g18 PendantCases.g760 ([0, 1, 7, 2, 3, 4, 5, 6, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg760) (by decide)

def g17p0 : Rule (edge g17) :=
  labelled_rule g17 g7 g18 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    3 13 (by exact @boundg7) (by exact @boundg18) (by decide) (by decide)

def g19 : Edges 13 := [(0,1), (0,9), (0,10), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (11,0), (12,0)]

def g20 : Edges 5 := []

def g21 : Edges 7 := [(0,1), (0,3), (0,4), (5,0), (6,0)]

theorem boundg20 : Universal (edge g20) 5 :=
  LeafCertificates.relabel g20 PendantCases.g98 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg98) (by decide)

theorem boundg21 : Universal (edge g21) 9 :=
  LeafCertificates.relabel g21 PortBatch.g425 ([2, 1, 0, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg425) (by decide)

def g19p2 : Rule (edge g19) :=
  labelled_rule g19 g20 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 9 (by exact @boundg20) (by exact @boundg21) (by decide) (by decide)

def g22 : Edges 2 := []

theorem boundg22 : Universal (edge g22) 2 :=
  LeafCertificates.relabel g22 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

def g19p0 : Rule (edge g19) :=
  labelled_rule g19 g22 g18 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 13 (by exact @boundg22) (by exact @boundg18) (by decide) (by decide)

def g23 : Edges 12 := [(0,1), (0,8), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (10,0), (11,0)]

noncomputable def middle1grade : Fin 12 → ℕ := ([0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g23) 17 4 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g23) middle1grade 17 4 8 {2}
    [(1,2,true,0), (0,1,false,0), (8,0,true,0), (9,0,true,0), (3,2,true,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (7,2,false,0), (10,0,false,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g23) (edge g6) middle1grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g24 : Edges 9 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1)]

theorem boundg24 : Universal (edge g24) 11 :=
  LeafCertificates.relabel g24 PendantCases.g763 ([0, 1, 6, 2, 3, 4, 5, 7, 8]).get true (by decide) (by decide) (by exact @PendantCases.boundg763) (by decide)

def g23p0 : Rule (edge g23) :=
  labelled_rule g23 g22 g24 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 11 (by exact @boundg22) (by exact @boundg24) (by decide) (by decide)

def g25 : Edges 11 := [(0,7), (0,8), (1,2), (3,1), (4,1), (5,1), (6,1), (9,0), (10,0)]

theorem boundg25 : Universal (edge g25) 13 :=
  LeafCertificates.relabel g25 PendantCorners61.g21 ([6, 0, 5, 1, 2, 3, 4, 9, 10, 7, 8]).get true (by decide) (by decide) (by exact @PendantCorners61.boundg21) (by decide)

def g23p1 : Rule (edge g23) :=
  labelled_rule g23 g25 g5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg25) (by exact @boundg5) (by decide) (by decide)

def g23p2 : Rule (edge g23) :=
  labelled_rule g23 g3 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 9 (by exact @boundg3) (by exact @boundg21) (by decide) (by decide)

def g26 : Edges 11 := [(0,1), (0,8), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (10,0)]

def g27 : Edges 6 := [(0,1), (0,3), (0,4), (5,0)]

theorem boundg27 : Universal (edge g27) 7 :=
  LeafCertificates.relabel g27 PortBatch.g373 ([1, 2, 5, 3, 4, 0]).get true (by decide) (by decide) (by exact @PortBatch.boundg373) (by decide)

def g26p2 : Rule (edge g26) :=
  labelled_rule g26 g3 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg3) (by exact @boundg27) (by decide) (by decide)

def g26p0 : Rule (edge g26) :=
  labelled_rule g26 g6 g24 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 11 (by exact @boundg6) (by exact @boundg24) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 15 :=
  by_window ([g26p2, g26p0] : List (Rule (edge g26))).get 15 1 7 (by decide) (by decide)

def g23p10 : Rule (edge g23) :=
  labelled_rule g23 g5 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10)]).get
    0 15 (by exact @boundg5) (by exact @boundg26) (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 17 :=
  ScoreSeed.by_scores ([g23p0, g23p1, g23p2, g23p10] : List (Rule (edge g23))).get 17 4 8 (by decide) middle1

def g19p4 : Rule (edge g19) :=
  labelled_rule g19 g5 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg5) (by exact @boundg23) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 19 :=
  by_window ([g19p2, g19p0, g19p4] : List (Rule (edge g19))).get 19 0 9 (by decide) (by decide)

def g17p11 : Rule (edge g17) :=
  labelled_rule g17 g5 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg5) (by exact @boundg19) (by decide) (by decide)

def g28 : Edges 8 := [(0,1), (0,3), (0,4), (5,0), (6,0), (7,0)]

def g29 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,0), (6,0)]

theorem boundg29 : Universal (edge g29) 11 :=
  LeafCertificates.relabel g29 PendantCases.g671 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg671) (by decide)

theorem boundg28 : Universal (edge g28) 11 :=
  combine_pieces g28 g29 g6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 1 (by exact @boundg29) (by exact @boundg6) (by decide) (by decide)

def g17p2 : Rule (edge g17) :=
  labelled_rule g17 g20 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 11 (by exact @boundg20) (by exact @boundg28) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 22 :=
  by_window ([g17p0, g17p11, g17p2] : List (Rule (edge g17))).get 22 0 11 (by decide) (by decide)

def labels3 : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

theorem case3 : Universal (PendantPivot.Growth (edge g16) 9 true 0 3) 36 := by
  apply PendantPivot.labelled (D:=(edge g16)) (p:=9) (edge g17) {0} 1 ⟨labels3,by decide⟩ rfl (by decide)
  intro V _ R law room
  exact RootBridge.one_branch (edge g17) 0 1 3 (edge g17)
    ⟨(Sum.elim (Sum.elim (fun _ => 0) ([1, 9, 10]).get) ([11]).get),by decide⟩ ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get,by decide⟩ rfl (by decide) (by decide)
    (by exact @boundg17) R law (by rw [Fintype.card_fin]; exact room)

def labels4 : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

theorem case4 : Universal (PendantPivot.Growth (edge g16) 9 true 1 2) 36 := by
  apply PendantPivot.labelled (D:=(edge g16)) (p:=9) (edge g17) {0} 1 ⟨labels4,by decide⟩ rfl (by decide)
  intro V _ R law room
  exact RootBridge.one_branch (edge g17) 0 2 2 (edge g17)
    ⟨(Sum.elim (Sum.elim (fun _ => 0) ([1, 9]).get) ([11, 12]).get),by decide⟩ ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get,by decide⟩ rfl (by decide) (by decide)
    (by exact @boundg17) R law (by rw [Fintype.card_fin]; exact room)

def labels5 : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

theorem case5 : Universal (PendantPivot.Growth (edge g16) 9 true 1 3) 36 := by
  apply PendantPivot.labelled (D:=(edge g16)) (p:=9) (edge g17) {0} 1 ⟨labels5,by decide⟩ rfl (by decide)
  intro V _ R law room
  exact RootBridge.one_branch (edge g17) 0 2 3 (edge g17)
    ⟨(Sum.elim (Sum.elim (fun _ => 0) ([1, 9, 10]).get) ([11, 12]).get),by decide⟩ ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get,by decide⟩ rfl (by decide) (by decide)
    (by exact @boundg17) R law (by rw [Fintype.card_fin]; exact room)

def labels6 : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

theorem case6 : Universal (PendantPivot.Growth (edge g16) 9 true 2 1) 36 := by
  apply PendantPivot.labelled (D:=(edge g16)) (p:=9) (edge g17) {0} 1 ⟨labels6,by decide⟩ rfl (by decide)
  intro V _ R law room
  exact RootBridge.one_branch (edge g17) 0 3 1 (edge g17)
    ⟨(Sum.elim (Sum.elim (fun _ => 0) ([1]).get) ([11, 12, 13]).get),by decide⟩ ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get,by decide⟩ rfl (by decide) (by decide)
    (by exact @boundg17) R law (by rw [Fintype.card_fin]; exact room)

def labels7 : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

theorem case7 : Universal (PendantPivot.Growth (edge g16) 9 true 2 2) 36 := by
  apply PendantPivot.labelled (D:=(edge g16)) (p:=9) (edge g17) {0} 1 ⟨labels7,by decide⟩ rfl (by decide)
  intro V _ R law room
  exact RootBridge.one_branch (edge g17) 0 3 2 (edge g17)
    ⟨(Sum.elim (Sum.elim (fun _ => 0) ([1, 9]).get) ([11, 12, 13]).get),by decide⟩ ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get,by decide⟩ rfl (by decide) (by decide)
    (by exact @boundg17) R law (by rw [Fintype.card_fin]; exact room)

def labels8 : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

theorem case8 : Universal (PendantPivot.Growth (edge g16) 9 true 2 3) 36 := by
  apply PendantPivot.labelled (D:=(edge g16)) (p:=9) (edge g17) {0} 1 ⟨labels8,by decide⟩ rfl (by decide)
  intro V _ R law room
  exact RootBridge.one_branch (edge g17) 0 3 3 (edge g17)
    ⟨(Sum.elim (Sum.elim (fun _ => 0) ([1, 9, 10]).get) ([11, 12, 13]).get),by decide⟩ ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get,by decide⟩ rfl (by decide) (by decide)
    (by exact @boundg17) R law (by rw [Fintype.card_fin]; exact room)

def g30 : Edges 16 := [(0,1), (0,11), (0,12), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (10,9), (13,0), (14,0), (15,0)]

def g31 : Edges 14 := [(0,1), (0,9), (0,10), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (11,0), (12,0), (13,0)]

theorem boundg31 : Universal (edge g31) 23 :=
  LeafCertificates.relabel g31 PendantCases.g664 ([8, 0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 9, 10, 11]).get true (by decide) (by decide) (by exact @PendantCases.boundg664) (by decide)

def labels9 : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

theorem case9 : Universal (PendantPivot.Growth (edge g30) 9 true 1 3) 37 := by
  apply PendantPivot.labelled (D:=(edge g30)) (p:=9) (edge g31) {0} 1 ⟨labels9,by decide⟩ rfl (by decide)
  intro V _ R law room
  exact RootBridge.one_branch (edge g31) 0 2 3 (edge g31)
    ⟨(Sum.elim (Sum.elim (fun _ => 0) ([1, 9, 10]).get) ([11, 12]).get),by decide⟩ ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get,by decide⟩ rfl (by decide) (by decide)
    (by exact @boundg31) R law (by rw [Fintype.card_fin]; exact room)

def labels10 : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

theorem case10 : Universal (PendantPivot.Growth (edge g30) 9 true 2 2) 37 := by
  apply PendantPivot.labelled (D:=(edge g30)) (p:=9) (edge g31) {0} 1 ⟨labels10,by decide⟩ rfl (by decide)
  intro V _ R law room
  exact RootBridge.one_branch (edge g31) 0 3 2 (edge g31)
    ⟨(Sum.elim (Sum.elim (fun _ => 0) ([1, 9]).get) ([11, 12, 13]).get),by decide⟩ ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get,by decide⟩ rfl (by decide) (by decide)
    (by exact @boundg31) R law (by rw [Fintype.card_fin]; exact room)

def labels11 : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

theorem case11 : Universal (PendantPivot.Growth (edge g30) 9 true 2 3) 37 := by
  apply PendantPivot.labelled (D:=(edge g30)) (p:=9) (edge g31) {0} 1 ⟨labels11,by decide⟩ rfl (by decide)
  intro V _ R law room
  exact RootBridge.one_branch (edge g31) 0 3 3 (edge g31)
    ⟨(Sum.elim (Sum.elim (fun _ => 0) ([1, 9, 10]).get) ([11, 12, 13]).get),by decide⟩ ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get,by decide⟩ rfl (by decide) (by decide)
    (by exact @boundg31) R law (by rw [Fintype.card_fin]; exact room)

def g32 : Edges 16 := [(0,1), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (10,9), (12,0), (13,0), (14,0), (15,0)]

def g33 : Edges 14 := [(0,1), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (10,0), (11,0), (12,0), (13,0)]

def g34 : Edges 8 := [(0,1), (0,3), (4,0), (5,0), (6,0), (7,0)]

def g35 : Edges 7 := [(0,1), (0,2), (3,0), (4,0), (5,0), (6,0)]

theorem boundg35 : Universal (edge g35) 11 :=
  LeafCertificates.relabel g35 PendantCases.g660 ([0, 5, 6, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PendantCases.boundg660) (by decide)

theorem boundg34 : Universal (edge g34) 11 :=
  combine_pieces g34 g35 g6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 1 (by exact @boundg35) (by exact @boundg6) (by decide) (by decide)

def g33p2 : Rule (edge g33) :=
  labelled_rule g33 g20 g34 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 11 (by exact @boundg20) (by exact @boundg34) (by decide) (by decide)

def g36 : Edges 13 := [(0,1), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (10,0), (11,0), (12,0)]

def g37 : Edges 7 := [(0,1), (0,3), (4,0), (5,0), (6,0)]

theorem boundg37 : Universal (edge g37) 9 :=
  LeafCertificates.relabel g37 g21 ([0, 5, 2, 6, 1, 3, 4]).get true (by decide) (by decide) (by exact @boundg21) (by decide)

def g36p2 : Rule (edge g36) :=
  labelled_rule g36 g20 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 9 (by exact @boundg20) (by exact @boundg37) (by decide) (by decide)

def g38 : Edges 12 := [(0,1), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (10,0), (11,0)]

def g39 : Edges 6 := [(0,1), (0,3), (4,0), (5,0)]

theorem boundg39 : Universal (edge g39) 7 :=
  LeafCertificates.relabel g39 PendantCases.g359 ([1, 0, 5, 4, 2, 3]).get false (by decide) (by decide) (by exact @PendantCases.boundg359) (by decide)

def g38p2 : Rule (edge g38) :=
  labelled_rule g38 g20 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 7 (by exact @boundg20) (by exact @boundg39) (by decide) (by decide)

def g40 : Edges 9 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g41 : Edges 8 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1)]

theorem boundg41 : Universal (edge g41) 13 :=
  LeafCertificates.relabel g41 PendantCases.g761 ([0, 1, 7, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg761) (by decide)

theorem boundg40 : Universal (edge g40) 13 :=
  combine_pieces g40 g41 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    13 1 (by exact @boundg41) (by exact @boundg6) (by decide) (by decide)

def g38p0 : Rule (edge g38) :=
  labelled_rule g38 g22 g40 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 13 (by exact @boundg22) (by exact @boundg40) (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 18 :=
  by_window ([g38p2, g38p0] : List (Rule (edge g38))).get 18 2 7 (by decide) (by decide)

def g36p10 : Rule (edge g36) :=
  labelled_rule g36 g5 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg5) (by exact @boundg38) (by decide) (by decide)

def g36p0 : Rule (edge g36) :=
  labelled_rule g36 g7 g40 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    3 13 (by exact @boundg7) (by exact @boundg40) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 21 :=
  by_window ([g36p2, g36p10, g36p0] : List (Rule (edge g36))).get 21 0 9 (by decide) (by decide)

def g33p10 : Rule (edge g33) :=
  labelled_rule g33 g5 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 21 (by exact @boundg5) (by exact @boundg36) (by decide) (by decide)

def g33p0 : Rule (edge g33) :=
  labelled_rule g33 g3 g40 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 13 (by exact @boundg3) (by exact @boundg40) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 25 :=
  by_window ([g33p2, g33p10, g33p0] : List (Rule (edge g33))).get 25 0 11 (by decide) (by decide)

def labels12 : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

theorem case12 : Universal (PendantPivot.Growth (edge g32) 9 true 3 2) 39 := by
  apply PendantPivot.labelled (D:=(edge g32)) (p:=9) (edge g33) {0} 1 ⟨labels12,by decide⟩ rfl (by decide)
  intro V _ R law room
  exact RootBridge.one_branch (edge g33) 0 4 2 (edge g33)
    ⟨(Sum.elim (Sum.elim (fun _ => 0) ([1, 9]).get) ([10, 11, 12, 13]).get),by decide⟩ ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get,by decide⟩ rfl (by decide) (by decide)
    (by exact @boundg33) R law (by rw [Fintype.card_fin]; exact room)

def g42 : Edges 16 := [(1,0), (1,4), (2,1), (3,2), (5,1), (6,1), (7,1), (8,1), (9,0), (10,9), (10,11), (12,9), (13,9), (14,9), (15,9)]

def g43 : Edges 14 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,0), (8,7), (8,9), (10,7), (11,7), (12,7), (13,7)]

def g44 : Edges 9 := [(2,0), (3,2), (3,4), (5,2), (6,2), (7,2), (8,2)]

def g45 : Edges 8 := [(1,0), (2,1), (2,3), (4,1), (5,1), (6,1), (7,1)]

def g46 : Edges 6 := [(0,1)]

theorem boundg46 : Universal (edge g46) 6 :=
  LeafCertificates.relabel g46 PortBatch.g508 ([5, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg508) (by decide)

def g45p1 : Rule (edge g45) :=
  labelled_rule g45 g46 g6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg46) (by exact @boundg6) (by decide) (by decide)

def g47 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1)]

theorem boundg47 : Universal (edge g47) 11 :=
  LeafCertificates.relabel g47 PendantCases.g669 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg669) (by decide)

def g45p3 : Rule (edge g45) :=
  labelled_rule g45 g47 g5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 0 (by exact @boundg47) (by exact @boundg5) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 12 :=
  by_window ([g45p1, g45p3] : List (Rule (edge g45))).get 12 6 0 (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 12 :=
  combine_pieces g44 g45 g6 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 1 (by exact @boundg45) (by exact @boundg6) (by decide) (by decide)

def g43p1 : Rule (edge g43) :=
  labelled_rule g43 g3 g44 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 12 (by exact @boundg3) (by exact @boundg44) (by decide) (by decide)

def g48 : Edges 13 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,0), (7,6), (7,8), (9,6), (10,6), (11,6), (12,6)]

def g48p1 : Rule (edge g48) :=
  labelled_rule g48 g7 g44 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @boundg7) (by exact @boundg44) (by decide) (by decide)

def g49 : Edges 6 := [(1,0), (1,2), (3,1), (4,1), (5,1)]

theorem boundg49 : Universal (edge g49) 9 :=
  LeafCertificates.relabel g49 g10 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg10) (by decide)

def g48p6 : Rule (edge g48) :=
  labelled_rule g48 g46 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 9 (by exact @boundg46) (by exact @boundg49) (by decide) (by decide)

def g50 : Edges 12 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,0), (8,6), (9,6), (10,6), (11,6)]

def g51 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,0), (7,6), (8,6), (9,6), (10,6)]

theorem boundg51 : Universal (edge g51) 17 :=
  LeafCertificates.relabel g51 PendantCases.g130 ([0, 1, 5, 2, 3, 4, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PendantCases.boundg130) (by decide)

theorem boundg50 : Universal (edge g50) 17 :=
  combine_pieces g50 g51 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 1 (by exact @boundg51) (by exact @boundg6) (by decide) (by decide)

def g48p7 : Rule (edge g48) :=
  labelled_rule g48 g5 g50 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg5) (by exact @boundg50) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 20 :=
  by_window ([g48p1, g48p6, g48p7] : List (Rule (edge g48))).get 20 0 9 (by decide) (by decide)

def g43p3 : Rule (edge g43) :=
  labelled_rule g43 g5 g48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg5) (by exact @boundg48) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 24 :=
  by_window ([g43p1, g43p3] : List (Rule (edge g43))).get 24 0 12 (by decide) (by decide)

def labels13 : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

theorem case13 : Universal (PendantPivot.Growth (edge g42) 2 true 2 2) 38 := by
  apply PendantPivot.labelled (D:=(edge g42)) (p:=2) (edge g43) {1} 1 ⟨labels13,by decide⟩ rfl (by decide)
  intro V _ R law room
  exact RootBridge.one_branch (edge g43) 1 3 2 (edge g43)
    ⟨(Sum.elim (Sum.elim (fun _ => 1) ([0, 2]).get) ([3, 4, 5]).get),by decide⟩ ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get,by decide⟩ rfl (by decide) (by decide)
    (by exact @boundg43) R law (by rw [Fintype.card_fin]; exact room)

def labels14 : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

theorem case14 : Universal (PendantPivot.Growth (edge g42) 2 true 3 1) 38 := by
  apply PendantPivot.labelled (D:=(edge g42)) (p:=2) (edge g43) {1} 1 ⟨labels14,by decide⟩ rfl (by decide)
  intro V _ R law room
  exact RootBridge.one_branch (edge g43) 1 4 1 (edge g43)
    ⟨(Sum.elim (Sum.elim (fun _ => 1) ([0]).get) ([3, 4, 5, 6]).get),by decide⟩ ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get,by decide⟩ rfl (by decide) (by decide)
    (by exact @boundg43) R law (by rw [Fintype.card_fin]; exact room)

def labels15 : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

theorem case15 : Universal (PendantPivot.Growth (edge g42) 2 true 3 2) 38 := by
  apply PendantPivot.labelled (D:=(edge g42)) (p:=2) (edge g43) {1} 1 ⟨labels15,by decide⟩ rfl (by decide)
  intro V _ R law room
  exact RootBridge.one_branch (edge g43) 1 4 2 (edge g43)
    ⟨(Sum.elim (Sum.elim (fun _ => 1) ([0, 2]).get) ([3, 4, 5, 6]).get),by decide⟩ ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get,by decide⟩ rfl (by decide) (by decide)
    (by exact @boundg43) R law (by rw [Fintype.card_fin]; exact room)

end SumnerLocal.ThreeArmBounds.Pivot.MarkedBranches
