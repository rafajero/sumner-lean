import Sumner_MixedBranch

namespace SumnerLocal.ThreeArmBounds.Pivot.CatalogMixed
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 1 := []

def g1 : Edges 14 := [(0,6), (1,0), (1,2), (1,3), (1,4), (1,5), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8)]

theorem boundg0 : Universal (edge g0) 1 :=
  LeafCertificates.relabel g0 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

def g2 : Edges 7 := [(0,6), (1,0), (1,2), (1,3), (1,4), (1,5)]

def g3 : Edges 7 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1)]

theorem boundg2 : Universal (edge g2) 12 :=
  LeafCertificates.relabel g2 PortBatch.g507 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg507) (by decide)

theorem boundg3 : Universal (edge g3) 11 :=
  LeafCertificates.relabel g3 PortPilot.g2 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortPilot.boundg2) (by decide)

theorem boundg1 : Universal (edge g1) 18 :=
  combine_pieces g1 g2 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 11 (by exact @boundg2) (by exact @boundg3) (by decide) (by decide)

private def m028385210v0Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
private theorem m028385210v0Outforward (t : ℕ) (h : 4≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385210.tree) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g0) (F:=edge g1) ⟨m028385210v0Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg1) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385210v0Outstrong (t : ℕ) (h : 4≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385210.tree) 0 true t) (29+2*t) := by exact @m028385210v0Outforward t h
noncomputable def m028385210v0Out : MixedBranch.Entry where
  id := "c16-028385210"
  G := PortBatch.entry028385210.tree
  pivot := 0
  outgoing := true
  threshold := 4
  strong := fun t h => by exact @m028385210v0Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case028385210) R law room
    · exact m028385210v0Outstrong t h R law (by omega)

def g4 : Edges 14 := [(0,13), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7), (7,11), (8,7), (9,7), (10,7), (12,6)]

def g5 : Edges 9 := [(0,8), (1,0), (1,2), (2,6), (3,2), (4,2), (5,2), (7,1)]

def g6 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

theorem boundg5 : Universal (edge g5) 12 :=
  LeafCertificates.relabel g5 PortPilot.g8 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PortPilot.boundg8) (by decide)

theorem boundg6 : Universal (edge g6) 8 :=
  LeafCertificates.relabel g6 PortBatch.g84 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg4 : Universal (edge g4) 17 :=
  combine_pieces g4 g5 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 8 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g7 : Edges 16 := [(0,15), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1), (8,0), (8,9), (9,13), (10,9), (11,9), (12,9), (14,8)]

private def m028385210v1Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028385210v1Inforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge g7) 1 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=1) (L:=edge g0) (F:=edge g4) ⟨m028385210v1Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg4) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385210v1Instrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385210.tree) 1 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028385210.tree) (edge g7) 1 t (29+2*t) (by decide) (by exact @m028385210v1Inforward t h)
noncomputable def m028385210v1In : MixedBranch.Entry where
  id := "c16-028385210"
  G := PortBatch.entry028385210.tree
  pivot := 1
  outgoing := false
  threshold := 3
  strong := fun t h => by exact @m028385210v1Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 1 false (by exact @PortBatch.case028385210) R law room
    · exact m028385210v1Instrong t h R law (by omega)

def g8 : Edges 14 := [(0,13), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1), (8,12), (9,8), (10,8), (11,8)]

def g9 : Edges 9 := [(0,8), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1)]

def g10 : Edges 5 := [(0,4), (1,0), (2,0), (3,0)]

theorem boundg9 : Universal (edge g9) 14 :=
  LeafCertificates.relabel g9 PortBatch.g128 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg128) (by decide)

theorem boundg10 : Universal (edge g10) 7 :=
  LeafCertificates.relabel g10 PortPilot.g3 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

theorem boundg8 : Universal (edge g8) 16 :=
  combine_pieces g8 g9 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8]).get
    14 7 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

private def m028385210v8Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
private theorem m028385210v8Inforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge g7) 8 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=8) (L:=edge g0) (F:=edge g8) ⟨m028385210v8Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg8) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385210v8Instrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385210.tree) 8 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028385210.tree) (edge g7) 8 t (29+2*t) (by decide) (by exact @m028385210v8Inforward t h)
noncomputable def m028385210v8In : MixedBranch.Entry where
  id := "c16-028385210"
  G := PortBatch.entry028385210.tree
  pivot := 8
  outgoing := false
  threshold := 2
  strong := fun t h => by exact @m028385210v8Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 8 false (by exact @PortBatch.case028385210) R law room
    · exact m028385210v8Instrong t h R law (by omega)

def g11 : Edges 14 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,12), (13,0)]

def g12 : Edges 11 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,9), (10,0)]

def g13 : Edges 3 := []

def g14 : Edges 11 := [(0,10), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1), (8,0), (9,8)]

noncomputable def middle0grade : Fin 11 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g14) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g14) middle0grade 16 6 8 {0}
    [(1,0,false,0), (8,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (9,8,false,0), (7,1,false,0), (10,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g14) (edge g0) middle0grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg0) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g15 : Edges 9 := [(0,6), (1,2), (1,3), (1,4), (1,5), (6,7), (8,0)]

def g16 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

def g17 : Edges 4 := [(0,1), (1,2), (3,0)]

theorem boundg16 : Universal (edge g16) 8 :=
  LeafCertificates.relabel g16 g6 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg6) (by decide)

theorem boundg17 : Universal (edge g17) 4 :=
  LeafCertificates.relabel g17 PortPilot.g12 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

theorem boundg15 : Universal (edge g15) 9 :=
  combine_pieces g15 g16 g17 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @boundg16) (by exact @boundg17) (by decide) (by decide)

def g12p1 : Rule (edge g12) :=
  labelled_rule g12 g15 g0 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8]).get
    9 1 (by exact @boundg15) (by exact @boundg0) (by decide) (by decide)

def g18 : Edges 0 := []

def g19 : Edges 10 := [(0,1), (0,7), (1,6), (7,8), (9,0)]

theorem boundg18 : Universal (edge g18) 0 :=
  LeafCertificates.relabel g18 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g20 : Edges 6 := [(0,1), (0,3), (1,2), (3,4), (5,0)]

def g21 : Edges 4 := []

theorem boundg20 : Universal (edge g20) 7 :=
  LeafCertificates.relabel g20 PortPilot.g23 ([1, 0, 5, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg23) (by decide)

theorem boundg21 : Universal (edge g21) 4 :=
  LeafCertificates.relabel g21 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg19 : Universal (edge g19) 10 :=
  combine_pieces g19 g20 g21 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 4 (by exact @boundg20) (by exact @boundg21) (by decide) (by decide)

def g12p2 : Rule (edge g12) :=
  labelled_rule g12 g18 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg18) (by exact @boundg19) (by decide) (by decide)

def g22 : Edges 10 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,8), (9,0)]

theorem boundg22 : Universal (edge g22) 14 :=
  LeafCertificates.relabel g22 PortPilot.g54 ([0, 3, 4, 5, 6, 7, 8, 1, 2, 9]).get false (by decide) (by decide) (by exact @PortPilot.boundg54) (by decide)

def g12p3 : Rule (edge g12) :=
  labelled_rule g12 g22 g18 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg22) (by exact @boundg18) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 16 :=
  ScoreSeed.by_scores ([g12p1, g12p2, g12p3] : List (Rule (edge g12))).get 16 7 9 (by decide) (PortOrder.turn_middle (D:=edge g12) (E:=edge g14) (by decide) middle0 (by decide))

theorem boundg13 : Universal (edge g13) 3 :=
  LeafCertificates.relabel g13 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg11 : Universal (edge g11) 16 :=
  combine_pieces g11 g12 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inl 9, .inl 10]).get
    16 3 (by exact @boundg12) (by exact @boundg13) (by decide) (by decide)

private def m028385210v9Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028385210v9Outforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385210.tree) 9 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=9) (L:=edge g0) (F:=edge g11) ⟨m028385210v9Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg11) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385210v9Outstrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385210.tree) 9 true t) (29+2*t) := by exact @m028385210v9Outforward t h
noncomputable def m028385210v9Out : MixedBranch.Entry where
  id := "c16-028385210"
  G := PortBatch.entry028385210.tree
  pivot := 9
  outgoing := true
  threshold := 2
  strong := fun t h => by exact @m028385210v9Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 9 true (by exact @PortBatch.case028385210) R law room
    · exact m028385210v9Outstrong t h R law (by omega)

def g23 : Edges 14 := [(0,6), (1,0), (1,2), (1,3), (1,4), (1,5), (7,13), (8,7), (8,9), (8,10), (11,8), (12,8)]

def g24 : Edges 7 := [(0,6), (1,0), (1,2), (1,3), (4,1), (5,1)]

theorem boundg24 : Universal (edge g24) 10 :=
  LeafCertificates.relabel g24 PortBatch.g93 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg93) (by decide)

theorem boundg23 : Universal (edge g23) 17 :=
  combine_pieces g23 g2 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 10 (by exact @boundg2) (by exact @boundg24) (by decide) (by decide)

private def m028385211v0Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
private theorem m028385211v0Outforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385211.tree) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g0) (F:=edge g23) ⟨m028385211v0Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg23) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385211v0Outstrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385211.tree) 0 true t) (29+2*t) := by exact @m028385211v0Outforward t h
noncomputable def m028385211v0Out : MixedBranch.Entry where
  id := "c16-028385211"
  G := PortBatch.entry028385211.tree
  pivot := 0
  outgoing := true
  threshold := 3
  strong := fun t h => by exact @m028385211v0Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case028385211) R law room
    · exact m028385211v0Outstrong t h R law (by omega)

def g25 : Edges 14 := [(0,13), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7), (7,10), (7,11), (8,7), (9,7), (12,6)]

def g26 : Edges 9 := [(0,8), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,1)]

theorem boundg26 : Universal (edge g26) 12 :=
  LeafCertificates.relabel g26 PortBatch.g101 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg101) (by decide)

theorem boundg25 : Universal (edge g25) 17 :=
  combine_pieces g25 g26 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 8 (by exact @boundg26) (by exact @boundg6) (by decide) (by decide)

def g27 : Edges 16 := [(0,15), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1), (8,0), (8,9), (9,12), (9,13), (10,9), (11,9), (14,8)]

private def m028385211v1Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028385211v1Inforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge g27) 1 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=1) (L:=edge g0) (F:=edge g25) ⟨m028385211v1Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg25) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385211v1Instrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385211.tree) 1 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028385211.tree) (edge g27) 1 t (29+2*t) (by decide) (by exact @m028385211v1Inforward t h)
noncomputable def m028385211v1In : MixedBranch.Entry where
  id := "c16-028385211"
  G := PortBatch.entry028385211.tree
  pivot := 1
  outgoing := false
  threshold := 3
  strong := fun t h => by exact @m028385211v1Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 1 false (by exact @PortBatch.case028385211) R law room
    · exact m028385211v1Instrong t h R law (by omega)

def g28 : Edges 14 := [(0,13), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1), (8,11), (8,12), (9,8), (10,8)]

def g29 : Edges 5 := [(0,3), (0,4), (1,0), (2,0)]

theorem boundg29 : Universal (edge g29) 7 :=
  LeafCertificates.relabel g29 PortBatch.g90 ([0, 3, 4, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem boundg28 : Universal (edge g28) 16 :=
  combine_pieces g28 g9 g29 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8]).get
    14 7 (by exact @boundg9) (by exact @boundg29) (by decide) (by decide)

private def m028385211v8Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
private theorem m028385211v8Inforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge g27) 8 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=8) (L:=edge g0) (F:=edge g28) ⟨m028385211v8Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg28) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385211v8Instrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385211.tree) 8 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028385211.tree) (edge g27) 8 t (29+2*t) (by decide) (by exact @m028385211v8Inforward t h)
noncomputable def m028385211v8In : MixedBranch.Entry where
  id := "c16-028385211"
  G := PortBatch.entry028385211.tree
  pivot := 8
  outgoing := false
  threshold := 2
  strong := fun t h => by exact @m028385211v8Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 8 false (by exact @PortBatch.case028385211) R law room
    · exact m028385211v8Instrong t h R law (by omega)

def g30 : Edges 2 := []

def g31 : Edges 13 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,11), (12,0)]

theorem boundg30 : Universal (edge g30) 2 :=
  LeafCertificates.relabel g30 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg31 : Universal (edge g31) 16 :=
  combine_pieces g31 g12 g30 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10]).get
    16 2 (by exact @boundg12) (by exact @boundg30) (by decide) (by decide)

private def m028385211v9Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inr (.inl 11), .inr (.inl 12)]).get
private theorem m028385211v9Outforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385211.tree) 9 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=9) (L:=edge g30) (F:=edge g31) ⟨m028385211v9Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg30) (by exact @boundg31) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385211v9Outstrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385211.tree) 9 true t) (29+2*t) := by exact @m028385211v9Outforward t h
noncomputable def m028385211v9Out : MixedBranch.Entry where
  id := "c16-028385211"
  G := PortBatch.entry028385211.tree
  pivot := 9
  outgoing := true
  threshold := 3
  strong := fun t h => by exact @m028385211v9Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 9 true (by exact @PortBatch.case028385211) R law room
    · exact m028385211v9Outstrong t h R law (by omega)

def g32 : Edges 14 := [(0,6), (1,0), (1,2), (1,3), (1,4), (1,5), (7,13), (8,7), (8,9), (10,8), (11,8), (12,8)]

def g33 : Edges 7 := [(0,6), (1,0), (1,2), (3,1), (4,1), (5,1)]

theorem boundg33 : Universal (edge g33) 9 :=
  LeafCertificates.relabel g33 PortBatch.g114 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

theorem boundg32 : Universal (edge g32) 16 :=
  combine_pieces g32 g2 g33 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 9 (by exact @boundg2) (by exact @boundg33) (by decide) (by decide)

private def m028385212v0Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
private theorem m028385212v0Outforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385212.tree) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g0) (F:=edge g32) ⟨m028385212v0Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg32) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385212v0Outstrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385212.tree) 0 true t) (29+2*t) := by exact @m028385212v0Outforward t h
noncomputable def m028385212v0Out : MixedBranch.Entry where
  id := "c16-028385212"
  G := PortBatch.entry028385212.tree
  pivot := 0
  outgoing := true
  threshold := 2
  strong := fun t h => by exact @m028385212v0Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case028385212) R law room
    · exact m028385212v0Outstrong t h R law (by omega)

def g34 : Edges 14 := [(0,13), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7), (7,9), (7,10), (7,11), (8,7), (12,6)]

def g35 : Edges 9 := [(0,8), (1,0), (1,2), (2,4), (2,5), (2,6), (3,2), (7,1)]

theorem boundg35 : Universal (edge g35) 12 :=
  LeafCertificates.relabel g35 PortBatch.g135 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg135) (by decide)

theorem boundg34 : Universal (edge g34) 17 :=
  combine_pieces g34 g35 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 8 (by exact @boundg35) (by exact @boundg6) (by decide) (by decide)

def g36 : Edges 16 := [(0,15), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1), (8,0), (8,9), (9,11), (9,12), (9,13), (10,9), (14,8)]

private def m028385212v1Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028385212v1Inforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge g36) 1 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=1) (L:=edge g0) (F:=edge g34) ⟨m028385212v1Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg34) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385212v1Instrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385212.tree) 1 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028385212.tree) (edge g36) 1 t (29+2*t) (by decide) (by exact @m028385212v1Inforward t h)
noncomputable def m028385212v1In : MixedBranch.Entry where
  id := "c16-028385212"
  G := PortBatch.entry028385212.tree
  pivot := 1
  outgoing := false
  threshold := 3
  strong := fun t h => by exact @m028385212v1Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 1 false (by exact @PortBatch.case028385212) R law room
    · exact m028385212v1Instrong t h R law (by omega)

def g37 : Edges 14 := [(0,13), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1), (8,10), (8,11), (8,12), (9,8)]

theorem boundg37 : Universal (edge g37) 16 :=
  LeafCertificates.relabel g37 PortBatch.g127 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @PortBatch.boundg127) (by decide)

private def m028385212v8Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
private theorem m028385212v8Inforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge g36) 8 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=8) (L:=edge g0) (F:=edge g37) ⟨m028385212v8Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg37) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385212v8Instrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385212.tree) 8 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028385212.tree) (edge g36) 8 t (29+2*t) (by decide) (by exact @m028385212v8Inforward t h)
noncomputable def m028385212v8In : MixedBranch.Entry where
  id := "c16-028385212"
  G := PortBatch.entry028385212.tree
  pivot := 8
  outgoing := false
  threshold := 2
  strong := fun t h => by exact @m028385212v8Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 8 false (by exact @PortBatch.case028385212) R law room
    · exact m028385212v8Instrong t h R law (by omega)

def g38 : Edges 12 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,10), (11,0)]

theorem boundg38 : Universal (edge g38) 16 :=
  combine_pieces g38 g12 g0 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inl 9, .inl 10]).get
    16 1 (by exact @boundg12) (by exact @boundg0) (by decide) (by decide)

private def m028385212v9Outmap : Fin 16 → Fin 3 ⊕ (Fin 12 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inr (.inl 10), .inr (.inl 11)]).get
private theorem m028385212v9Outforward (t : ℕ) (h : 4≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385212.tree) 9 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=9) (L:=edge g13) (F:=edge g38) ⟨m028385212v9Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg13) (by exact @boundg38) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385212v9Outstrong (t : ℕ) (h : 4≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385212.tree) 9 true t) (29+2*t) := by exact @m028385212v9Outforward t h
noncomputable def m028385212v9Out : MixedBranch.Entry where
  id := "c16-028385212"
  G := PortBatch.entry028385212.tree
  pivot := 9
  outgoing := true
  threshold := 4
  strong := fun t h => by exact @m028385212v9Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 9 true (by exact @PortBatch.case028385212) R law room
    · exact m028385212v9Outstrong t h R law (by omega)

def g39 : Edges 14 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1), (7,13), (8,7), (8,9), (8,10), (11,8), (12,8)]

theorem boundg39 : Universal (edge g39) 17 :=
  combine_pieces g39 g3 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    11 10 (by exact @boundg3) (by exact @boundg24) (by decide) (by decide)

private def m028385220v0Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
private theorem m028385220v0Outforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385220.tree) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g0) (F:=edge g39) ⟨m028385220v0Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg39) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385220v0Outstrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385220.tree) 0 true t) (29+2*t) := by exact @m028385220v0Outforward t h
noncomputable def m028385220v0Out : MixedBranch.Entry where
  id := "c16-028385220"
  G := PortBatch.entry028385220.tree
  pivot := 0
  outgoing := true
  threshold := 3
  strong := fun t h => by exact @m028385220v0Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case028385220) R law room
    · exact m028385220v0Outstrong t h R law (by omega)

def g40 : Edges 14 := [(0,13), (1,5), (2,1), (3,1), (4,1), (6,0), (6,7), (7,10), (7,11), (8,7), (9,7), (12,6)]

theorem boundg40 : Universal (edge g40) 16 :=
  LeafCertificates.relabel g40 PortBatch.g165 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @PortBatch.boundg165) (by decide)

def g41 : Edges 16 := [(0,15), (1,0), (1,2), (2,6), (3,2), (4,2), (5,2), (7,1), (8,0), (8,9), (9,12), (9,13), (10,9), (11,9), (14,8)]

private def m028385220v1Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028385220v1Inforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge g41) 1 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=1) (L:=edge g0) (F:=edge g40) ⟨m028385220v1Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg40) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385220v1Instrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385220.tree) 1 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028385220.tree) (edge g41) 1 t (29+2*t) (by decide) (by exact @m028385220v1Inforward t h)
noncomputable def m028385220v1In : MixedBranch.Entry where
  id := "c16-028385220"
  G := PortBatch.entry028385220.tree
  pivot := 1
  outgoing := false
  threshold := 2
  strong := fun t h => by exact @m028385220v1Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 1 false (by exact @PortBatch.case028385220) R law room
    · exact m028385220v1Instrong t h R law (by omega)

def g42 : Edges 14 := [(0,1), (0,6), (1,5), (6,12), (7,6), (7,8), (7,9), (10,7), (11,7), (13,0)]

theorem boundg42 : Universal (edge g42) 14 :=
  LeafCertificates.relabel g42 PortBatch.g166 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg166) (by decide)

private def m028385220v2Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028385220v2Outforward (t : ℕ) (h : 0≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385220.tree) 2 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=2) (L:=edge g0) (F:=edge g42) ⟨m028385220v2Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg42) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385220v2Outstrong (t : ℕ) (h : 0≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385220.tree) 2 true t) (29+2*t) := by exact @m028385220v2Outforward t h
noncomputable def m028385220v2Out : MixedBranch.Entry where
  id := "c16-028385220"
  G := PortBatch.entry028385220.tree
  pivot := 2
  outgoing := true
  threshold := 0
  strong := fun t h => by exact @m028385220v2Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case028385220) R law room
    · exact m028385220v2Outstrong t h R law (by omega)

def g43 : Edges 14 := [(0,13), (1,0), (1,2), (2,6), (3,2), (4,2), (5,2), (7,1), (8,11), (8,12), (9,8), (10,8)]

theorem boundg43 : Universal (edge g43) 16 :=
  combine_pieces g43 g5 g29 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8]).get
    12 7 (by exact @boundg5) (by exact @boundg29) (by decide) (by decide)

private def m028385220v8Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
private theorem m028385220v8Inforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge g41) 8 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=8) (L:=edge g0) (F:=edge g43) ⟨m028385220v8Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg43) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385220v8Instrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385220.tree) 8 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028385220.tree) (edge g41) 8 t (29+2*t) (by decide) (by exact @m028385220v8Inforward t h)
noncomputable def m028385220v8In : MixedBranch.Entry where
  id := "c16-028385220"
  G := PortBatch.entry028385220.tree
  pivot := 8
  outgoing := false
  threshold := 2
  strong := fun t h => by exact @m028385220v8Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 8 false (by exact @PortBatch.case028385220) R law room
    · exact m028385220v8Instrong t h R law (by omega)

def g44 : Edges 13 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,11), (12,0)]

theorem boundg44 : Universal (edge g44) 15 :=
  LeafCertificates.relabel g44 PortPilot.g112 ([0, 5, 6, 7, 8, 9, 10, 11, 1, 2, 3, 4, 12]).get false (by decide) (by decide) (by exact @PortPilot.boundg112) (by decide)

private def m028385220v9Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inr (.inl 11), .inr (.inl 12)]).get
private theorem m028385220v9Outforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385220.tree) 9 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=9) (L:=edge g30) (F:=edge g44) ⟨m028385220v9Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg30) (by exact @boundg44) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385220v9Outstrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385220.tree) 9 true t) (29+2*t) := by exact @m028385220v9Outforward t h
noncomputable def m028385220v9Out : MixedBranch.Entry where
  id := "c16-028385220"
  G := PortBatch.entry028385220.tree
  pivot := 9
  outgoing := true
  threshold := 2
  strong := fun t h => by exact @m028385220v9Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 9 true (by exact @PortBatch.case028385220) R law room
    · exact m028385220v9Outstrong t h R law (by omega)

def g45 : Edges 14 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1), (7,13), (8,7), (8,9), (10,8), (11,8), (12,8)]

theorem boundg45 : Universal (edge g45) 16 :=
  LeafCertificates.relabel g45 PortBatch.g214 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg214) (by decide)

private def m028385221v0Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
private theorem m028385221v0Outforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385221.tree) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g0) (F:=edge g45) ⟨m028385221v0Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg45) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385221v0Outstrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385221.tree) 0 true t) (29+2*t) := by exact @m028385221v0Outforward t h
noncomputable def m028385221v0Out : MixedBranch.Entry where
  id := "c16-028385221"
  G := PortBatch.entry028385221.tree
  pivot := 0
  outgoing := true
  threshold := 2
  strong := fun t h => by exact @m028385221v0Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case028385221) R law room
    · exact m028385221v0Outstrong t h R law (by omega)

def g46 : Edges 14 := [(0,13), (1,5), (2,1), (3,1), (4,1), (6,0), (6,7), (7,9), (7,10), (7,11), (8,7), (12,6)]

theorem boundg46 : Universal (edge g46) 16 :=
  LeafCertificates.relabel g46 PortBatch.g215 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @PortBatch.boundg215) (by decide)

def g47 : Edges 16 := [(0,15), (1,0), (1,2), (2,6), (3,2), (4,2), (5,2), (7,1), (8,0), (8,9), (9,11), (9,12), (9,13), (10,9), (14,8)]

private def m028385221v1Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028385221v1Inforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge g47) 1 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=1) (L:=edge g0) (F:=edge g46) ⟨m028385221v1Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg46) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385221v1Instrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385221.tree) 1 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028385221.tree) (edge g47) 1 t (29+2*t) (by decide) (by exact @m028385221v1Inforward t h)
noncomputable def m028385221v1In : MixedBranch.Entry where
  id := "c16-028385221"
  G := PortBatch.entry028385221.tree
  pivot := 1
  outgoing := false
  threshold := 2
  strong := fun t h => by exact @m028385221v1Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 1 false (by exact @PortBatch.case028385221) R law room
    · exact m028385221v1Instrong t h R law (by omega)

def g48 : Edges 14 := [(0,1), (0,6), (1,5), (6,12), (7,6), (7,8), (9,7), (10,7), (11,7), (13,0)]

theorem boundg48 : Universal (edge g48) 14 :=
  LeafCertificates.relabel g48 PortBatch.g133 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg133) (by decide)

private def m028385221v2Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028385221v2Outforward (t : ℕ) (h : 0≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385221.tree) 2 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=2) (L:=edge g0) (F:=edge g48) ⟨m028385221v2Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg48) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385221v2Outstrong (t : ℕ) (h : 0≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385221.tree) 2 true t) (29+2*t) := by exact @m028385221v2Outforward t h
noncomputable def m028385221v2Out : MixedBranch.Entry where
  id := "c16-028385221"
  G := PortBatch.entry028385221.tree
  pivot := 2
  outgoing := true
  threshold := 0
  strong := fun t h => by exact @m028385221v2Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case028385221) R law room
    · exact m028385221v2Outstrong t h R law (by omega)

def g49 : Edges 14 := [(0,13), (1,0), (1,2), (2,6), (3,2), (4,2), (5,2), (7,1), (8,10), (8,11), (8,12), (9,8)]

def g50 : Edges 5 := [(0,2), (0,3), (0,4), (1,0)]

theorem boundg50 : Universal (edge g50) 7 :=
  LeafCertificates.relabel g50 g10 ([0, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg10) (by decide)

theorem boundg49 : Universal (edge g49) 16 :=
  combine_pieces g49 g5 g50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8]).get
    12 7 (by exact @boundg5) (by exact @boundg50) (by decide) (by decide)

private def m028385221v8Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
private theorem m028385221v8Inforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge g47) 8 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=8) (L:=edge g0) (F:=edge g49) ⟨m028385221v8Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg49) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385221v8Instrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385221.tree) 8 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028385221.tree) (edge g47) 8 t (29+2*t) (by decide) (by exact @m028385221v8Inforward t h)
noncomputable def m028385221v8In : MixedBranch.Entry where
  id := "c16-028385221"
  G := PortBatch.entry028385221.tree
  pivot := 8
  outgoing := false
  threshold := 2
  strong := fun t h => by exact @m028385221v8Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 8 false (by exact @PortBatch.case028385221) R law room
    · exact m028385221v8Instrong t h R law (by omega)

def g51 : Edges 12 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,10), (11,0)]

theorem boundg51 : Universal (edge g51) 15 :=
  LeafCertificates.relabel g51 PortPilot.g108 ([0, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 11]).get false (by decide) (by decide) (by exact @PortPilot.boundg108) (by decide)

private def m028385221v9Outmap : Fin 16 → Fin 3 ⊕ (Fin 12 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inr (.inl 10), .inr (.inl 11)]).get
private theorem m028385221v9Outforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385221.tree) 9 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=9) (L:=edge g13) (F:=edge g51) ⟨m028385221v9Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg13) (by exact @boundg51) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385221v9Outstrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385221.tree) 9 true t) (29+2*t) := by exact @m028385221v9Outforward t h
noncomputable def m028385221v9Out : MixedBranch.Entry where
  id := "c16-028385221"
  G := PortBatch.entry028385221.tree
  pivot := 9
  outgoing := true
  threshold := 3
  strong := fun t h => by exact @m028385221v9Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 9 true (by exact @PortBatch.case028385221) R law room
    · exact m028385221v9Outstrong t h R law (by omega)

def g52 : Edges 14 := [(0,6), (1,0), (1,2), (1,3), (4,1), (5,1), (7,13), (8,7), (8,9), (8,10), (11,8), (12,8)]

theorem boundg52 : Universal (edge g52) 17 :=
  LeafCertificates.relabel g52 PortBatch.g237 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg237) (by decide)

private def m028385228v0Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
private theorem m028385228v0Outforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385228.tree) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g0) (F:=edge g52) ⟨m028385228v0Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg52) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385228v0Outstrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385228.tree) 0 true t) (29+2*t) := by exact @m028385228v0Outforward t h
noncomputable def m028385228v0Out : MixedBranch.Entry where
  id := "c16-028385228"
  G := PortBatch.entry028385228.tree
  pivot := 0
  outgoing := true
  threshold := 3
  strong := fun t h => by exact @m028385228v0Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case028385228) R law room
    · exact m028385228v0Outstrong t h R law (by omega)

def g53 : Edges 14 := [(0,13), (1,4), (1,5), (2,1), (3,1), (6,0), (6,7), (7,10), (7,11), (8,7), (9,7), (12,6)]

theorem boundg53 : Universal (edge g53) 16 :=
  LeafCertificates.relabel g53 PortBatch.g236 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @PortBatch.boundg236) (by decide)

def g54 : Edges 16 := [(0,15), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,1), (8,0), (8,9), (9,12), (9,13), (10,9), (11,9), (14,8)]

private def m028385228v1Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028385228v1Inforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge g54) 1 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=1) (L:=edge g0) (F:=edge g53) ⟨m028385228v1Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg53) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385228v1Instrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385228.tree) 1 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028385228.tree) (edge g54) 1 t (29+2*t) (by decide) (by exact @m028385228v1Inforward t h)
noncomputable def m028385228v1In : MixedBranch.Entry where
  id := "c16-028385228"
  G := PortBatch.entry028385228.tree
  pivot := 1
  outgoing := false
  threshold := 2
  strong := fun t h => by exact @m028385228v1Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 1 false (by exact @PortBatch.case028385228) R law room
    · exact m028385228v1Instrong t h R law (by omega)

def g55 : Edges 13 := [(0,1), (0,5), (1,4), (5,11), (6,5), (6,7), (6,8), (9,6), (10,6), (12,0)]

theorem boundg55 : Universal (edge g55) 14 :=
  LeafCertificates.relabel g55 PortBatch.g170 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @PortBatch.boundg170) (by decide)

private def m028385228v2Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
private theorem m028385228v2Outforward (t : ℕ) (h : 1≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385228.tree) 2 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=2) (L:=edge g30) (F:=edge g55) ⟨m028385228v2Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg30) (by exact @boundg55) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385228v2Outstrong (t : ℕ) (h : 1≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385228.tree) 2 true t) (29+2*t) := by exact @m028385228v2Outforward t h
noncomputable def m028385228v2Out : MixedBranch.Entry where
  id := "c16-028385228"
  G := PortBatch.entry028385228.tree
  pivot := 2
  outgoing := true
  threshold := 1
  strong := fun t h => by exact @m028385228v2Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case028385228) R law room
    · exact m028385228v2Outstrong t h R law (by omega)

def g56 : Edges 14 := [(0,13), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,1), (8,11), (8,12), (9,8), (10,8)]

theorem boundg56 : Universal (edge g56) 16 :=
  LeafCertificates.relabel g56 g53 ([0, 6, 7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 5, 13]).get false (by decide) (by decide) (by exact @boundg53) (by decide)

private def m028385228v8Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
private theorem m028385228v8Inforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge g54) 8 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=8) (L:=edge g0) (F:=edge g56) ⟨m028385228v8Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg56) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385228v8Instrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385228.tree) 8 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028385228.tree) (edge g54) 8 t (29+2*t) (by decide) (by exact @m028385228v8Inforward t h)
noncomputable def m028385228v8In : MixedBranch.Entry where
  id := "c16-028385228"
  G := PortBatch.entry028385228.tree
  pivot := 8
  outgoing := false
  threshold := 2
  strong := fun t h => by exact @m028385228v8Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 8 false (by exact @PortBatch.case028385228) R law room
    · exact m028385228v8Instrong t h R law (by omega)

def g57 : Edges 13 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (5,2), (6,2), (8,11), (12,0)]

theorem boundg57 : Universal (edge g57) 14 :=
  LeafCertificates.relabel g57 g55 ([0, 5, 6, 7, 8, 9, 10, 11, 1, 2, 3, 4, 12]).get false (by decide) (by decide) (by exact @boundg55) (by decide)

private def m028385228v9Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inr (.inl 11), .inr (.inl 12)]).get
private theorem m028385228v9Outforward (t : ℕ) (h : 1≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385228.tree) 9 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=9) (L:=edge g30) (F:=edge g57) ⟨m028385228v9Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg30) (by exact @boundg57) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385228v9Outstrong (t : ℕ) (h : 1≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385228.tree) 9 true t) (29+2*t) := by exact @m028385228v9Outforward t h
noncomputable def m028385228v9Out : MixedBranch.Entry where
  id := "c16-028385228"
  G := PortBatch.entry028385228.tree
  pivot := 9
  outgoing := true
  threshold := 1
  strong := fun t h => by exact @m028385228v9Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 9 true (by exact @PortBatch.case028385228) R law room
    · exact m028385228v9Outstrong t h R law (by omega)

def g58 : Edges 14 := [(0,6), (1,0), (1,2), (1,3), (4,1), (5,1), (7,13), (8,7), (8,9), (10,8), (11,8), (12,8)]

theorem boundg58 : Universal (edge g58) 16 :=
  LeafCertificates.relabel g58 PortBatch.g260 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg260) (by decide)

private def m028385229v0Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
private theorem m028385229v0Outforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385229.tree) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g0) (F:=edge g58) ⟨m028385229v0Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg58) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385229v0Outstrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385229.tree) 0 true t) (29+2*t) := by exact @m028385229v0Outforward t h
noncomputable def m028385229v0Out : MixedBranch.Entry where
  id := "c16-028385229"
  G := PortBatch.entry028385229.tree
  pivot := 0
  outgoing := true
  threshold := 2
  strong := fun t h => by exact @m028385229v0Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case028385229) R law room
    · exact m028385229v0Outstrong t h R law (by omega)

def g59 : Edges 14 := [(0,13), (1,4), (1,5), (2,1), (3,1), (6,0), (6,7), (7,9), (7,10), (7,11), (8,7), (12,6)]

theorem boundg59 : Universal (edge g59) 16 :=
  LeafCertificates.relabel g59 PortBatch.g261 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @PortBatch.boundg261) (by decide)

def g60 : Edges 16 := [(0,15), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,1), (8,0), (8,9), (9,11), (9,12), (9,13), (10,9), (14,8)]

private def m028385229v1Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028385229v1Inforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge g60) 1 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=1) (L:=edge g0) (F:=edge g59) ⟨m028385229v1Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg59) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385229v1Instrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385229.tree) 1 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028385229.tree) (edge g60) 1 t (29+2*t) (by decide) (by exact @m028385229v1Inforward t h)
noncomputable def m028385229v1In : MixedBranch.Entry where
  id := "c16-028385229"
  G := PortBatch.entry028385229.tree
  pivot := 1
  outgoing := false
  threshold := 2
  strong := fun t h => by exact @m028385229v1Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 1 false (by exact @PortBatch.case028385229) R law room
    · exact m028385229v1Instrong t h R law (by omega)

def g61 : Edges 13 := [(0,1), (0,5), (1,4), (5,11), (6,5), (6,7), (8,6), (9,6), (10,6), (12,0)]

theorem boundg61 : Universal (edge g61) 14 :=
  LeafCertificates.relabel g61 PortBatch.g138 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @PortBatch.boundg138) (by decide)

private def m028385229v2Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
private theorem m028385229v2Outforward (t : ℕ) (h : 1≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385229.tree) 2 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=2) (L:=edge g30) (F:=edge g61) ⟨m028385229v2Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg30) (by exact @boundg61) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385229v2Outstrong (t : ℕ) (h : 1≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385229.tree) 2 true t) (29+2*t) := by exact @m028385229v2Outforward t h
noncomputable def m028385229v2Out : MixedBranch.Entry where
  id := "c16-028385229"
  G := PortBatch.entry028385229.tree
  pivot := 2
  outgoing := true
  threshold := 1
  strong := fun t h => by exact @m028385229v2Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case028385229) R law room
    · exact m028385229v2Outstrong t h R law (by omega)

def g62 : Edges 14 := [(0,13), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,1), (8,10), (8,11), (8,12), (9,8)]

theorem boundg62 : Universal (edge g62) 16 :=
  combine_pieces g62 g26 g50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8]).get
    12 7 (by exact @boundg26) (by exact @boundg50) (by decide) (by decide)

private def m028385229v8Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
private theorem m028385229v8Inforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge g60) 8 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=8) (L:=edge g0) (F:=edge g62) ⟨m028385229v8Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg62) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385229v8Instrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385229.tree) 8 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028385229.tree) (edge g60) 8 t (29+2*t) (by decide) (by exact @m028385229v8Inforward t h)
noncomputable def m028385229v8In : MixedBranch.Entry where
  id := "c16-028385229"
  G := PortBatch.entry028385229.tree
  pivot := 8
  outgoing := false
  threshold := 2
  strong := fun t h => by exact @m028385229v8Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 8 false (by exact @PortBatch.case028385229) R law room
    · exact m028385229v8Instrong t h R law (by omega)

def g63 : Edges 12 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (5,2), (6,2), (8,10), (11,0)]

theorem boundg63 : Universal (edge g63) 14 :=
  LeafCertificates.relabel g63 PortBatch.g205 ([0, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 11]).get false (by decide) (by decide) (by exact @PortBatch.boundg205) (by decide)

private def m028385229v9Outmap : Fin 16 → Fin 3 ⊕ (Fin 12 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inr (.inl 10), .inr (.inl 11)]).get
private theorem m028385229v9Outforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385229.tree) 9 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=9) (L:=edge g13) (F:=edge g63) ⟨m028385229v9Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg13) (by exact @boundg63) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385229v9Outstrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385229.tree) 9 true t) (29+2*t) := by exact @m028385229v9Outforward t h
noncomputable def m028385229v9Out : MixedBranch.Entry where
  id := "c16-028385229"
  G := PortBatch.entry028385229.tree
  pivot := 9
  outgoing := true
  threshold := 2
  strong := fun t h => by exact @m028385229v9Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 9 true (by exact @PortBatch.case028385229) R law room
    · exact m028385229v9Outstrong t h R law (by omega)

def g64 : Edges 14 := [(0,6), (1,0), (1,2), (3,1), (4,1), (5,1), (7,13), (8,7), (8,9), (10,8), (11,8), (12,8)]

theorem boundg64 : Universal (edge g64) 16 :=
  LeafCertificates.relabel g64 PortBatch.g274 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg274) (by decide)

private def m028385236v0Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
private theorem m028385236v0Outforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385236.tree) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g0) (F:=edge g64) ⟨m028385236v0Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg64) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385236v0Outstrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385236.tree) 0 true t) (29+2*t) := by exact @m028385236v0Outforward t h
noncomputable def m028385236v0Out : MixedBranch.Entry where
  id := "c16-028385236"
  G := PortBatch.entry028385236.tree
  pivot := 0
  outgoing := true
  threshold := 2
  strong := fun t h => by exact @m028385236v0Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case028385236) R law room
    · exact m028385236v0Outstrong t h R law (by omega)

def g65 : Edges 14 := [(0,13), (1,3), (1,4), (1,5), (2,1), (6,0), (6,7), (7,9), (7,10), (7,11), (8,7), (12,6)]

theorem boundg65 : Universal (edge g65) 16 :=
  LeafCertificates.relabel g65 PortBatch.g275 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @PortBatch.boundg275) (by decide)

def g66 : Edges 16 := [(0,15), (1,0), (1,2), (2,4), (2,5), (2,6), (3,2), (7,1), (8,0), (8,9), (9,11), (9,12), (9,13), (10,9), (14,8)]

private def m028385236v1Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028385236v1Inforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge g66) 1 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=1) (L:=edge g0) (F:=edge g65) ⟨m028385236v1Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg65) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385236v1Instrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385236.tree) 1 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028385236.tree) (edge g66) 1 t (29+2*t) (by decide) (by exact @m028385236v1Inforward t h)
noncomputable def m028385236v1In : MixedBranch.Entry where
  id := "c16-028385236"
  G := PortBatch.entry028385236.tree
  pivot := 1
  outgoing := false
  threshold := 2
  strong := fun t h => by exact @m028385236v1Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 1 false (by exact @PortBatch.case028385236) R law room
    · exact m028385236v1Instrong t h R law (by omega)

def g67 : Edges 12 := [(0,1), (0,4), (1,3), (4,10), (5,4), (5,6), (7,5), (8,5), (9,5), (11,0)]

theorem boundg67 : Universal (edge g67) 14 :=
  LeafCertificates.relabel g67 PortBatch.g157 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @PortBatch.boundg157) (by decide)

private def m028385236v2Outmap : Fin 16 → Fin 3 ⊕ (Fin 12 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
private theorem m028385236v2Outforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385236.tree) 2 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=2) (L:=edge g13) (F:=edge g67) ⟨m028385236v2Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg13) (by exact @boundg67) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385236v2Outstrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385236.tree) 2 true t) (29+2*t) := by exact @m028385236v2Outforward t h
noncomputable def m028385236v2Out : MixedBranch.Entry where
  id := "c16-028385236"
  G := PortBatch.entry028385236.tree
  pivot := 2
  outgoing := true
  threshold := 2
  strong := fun t h => by exact @m028385236v2Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case028385236) R law room
    · exact m028385236v2Outstrong t h R law (by omega)

def g68 : Edges 14 := [(0,13), (1,0), (1,2), (2,4), (2,5), (2,6), (3,2), (7,1), (8,10), (8,11), (8,12), (9,8)]

theorem boundg68 : Universal (edge g68) 16 :=
  LeafCertificates.relabel g68 g65 ([0, 6, 7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 5, 13]).get false (by decide) (by decide) (by exact @boundg65) (by decide)

private def m028385236v8Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
private theorem m028385236v8Inforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge g66) 8 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=8) (L:=edge g0) (F:=edge g68) ⟨m028385236v8Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg68) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385236v8Instrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385236.tree) 8 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028385236.tree) (edge g66) 8 t (29+2*t) (by decide) (by exact @m028385236v8Inforward t h)
noncomputable def m028385236v8In : MixedBranch.Entry where
  id := "c16-028385236"
  G := PortBatch.entry028385236.tree
  pivot := 8
  outgoing := false
  threshold := 2
  strong := fun t h => by exact @m028385236v8Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 8 false (by exact @PortBatch.case028385236) R law room
    · exact m028385236v8Instrong t h R law (by omega)

def g69 : Edges 12 := [(0,1), (0,8), (1,7), (2,1), (2,3), (4,2), (5,2), (6,2), (8,10), (11,0)]

theorem boundg69 : Universal (edge g69) 14 :=
  LeafCertificates.relabel g69 g67 ([0, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 11]).get false (by decide) (by decide) (by exact @boundg67) (by decide)

private def m028385236v9Outmap : Fin 16 → Fin 3 ⊕ (Fin 12 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inr (.inl 10), .inr (.inl 11)]).get
private theorem m028385236v9Outforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385236.tree) 9 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=9) (L:=edge g13) (F:=edge g69) ⟨m028385236v9Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg13) (by exact @boundg69) t R law
  rw [Fintype.card_fin]; omega

private theorem m028385236v9Outstrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028385236.tree) 9 true t) (29+2*t) := by exact @m028385236v9Outforward t h
noncomputable def m028385236v9Out : MixedBranch.Entry where
  id := "c16-028385236"
  G := PortBatch.entry028385236.tree
  pivot := 9
  outgoing := true
  threshold := 2
  strong := fun t h => by exact @m028385236v9Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 9 true (by exact @PortBatch.case028385236) R law room
    · exact m028385236v9Outstrong t h R law (by omega)

def g70 : Edges 13 := [(0,6), (1,0), (2,1), (3,1), (4,1), (5,1), (8,7), (8,9), (8,10), (8,11), (12,8)]

def g71 : Edges 7 := [(0,6), (1,0), (2,1), (3,1), (4,1), (5,1)]

def g72 : Edges 6 := [(1,0), (1,2), (1,3), (1,4), (5,1)]

theorem boundg71 : Universal (edge g71) 10 :=
  LeafCertificates.relabel g71 PortBatch.g298 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg298) (by decide)

theorem boundg72 : Universal (edge g72) 9 :=
  LeafCertificates.relabel g72 PortBatch.g290 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

theorem boundg70 : Universal (edge g70) 16 :=
  combine_pieces g70 g71 g72 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 9 (by exact @boundg71) (by exact @boundg72) (by decide) (by decide)

private def m028387620v0Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1]).get
private theorem m028387620v0Outforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387620.tree) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g30) (F:=edge g70) ⟨m028387620v0Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg30) (by exact @boundg70) t R law
  rw [Fintype.card_fin]; omega

private theorem m028387620v0Outstrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387620.tree) 0 true t) (29+2*t) := by exact @m028387620v0Outforward t h
noncomputable def m028387620v0Out : MixedBranch.Entry where
  id := "c16-028387620"
  G := PortBatch.entry028387620.tree
  pivot := 0
  outgoing := true
  threshold := 3
  strong := fun t h => by exact @m028387620v0Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case028387620) R law room
    · exact m028387620v0Outstrong t h R law (by omega)

def g73 : Edges 14 := [(0,12), (0,13), (1,2), (1,3), (1,4), (1,5), (6,0), (6,7), (7,11), (8,7), (9,7), (10,7)]

def g74 : Edges 9 := [(0,7), (0,8), (1,0), (1,2), (2,6), (3,2), (4,2), (5,2)]

theorem boundg74 : Universal (edge g74) 13 :=
  LeafCertificates.relabel g74 PortBatch.g318 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg318) (by decide)

theorem boundg73 : Universal (edge g73) 17 :=
  combine_pieces g73 g74 g16 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 8 (by exact @boundg74) (by exact @boundg16) (by decide) (by decide)

def g75 : Edges 16 := [(0,14), (0,15), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (7,1), (8,0), (8,9), (9,13), (10,9), (11,9), (12,9)]

private def m028387620v1Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028387620v1Inforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge g75) 1 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=1) (L:=edge g0) (F:=edge g73) ⟨m028387620v1Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg73) t R law
  rw [Fintype.card_fin]; omega

private theorem m028387620v1Instrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387620.tree) 1 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028387620.tree) (edge g75) 1 t (29+2*t) (by decide) (by exact @m028387620v1Inforward t h)
noncomputable def m028387620v1In : MixedBranch.Entry where
  id := "c16-028387620"
  G := PortBatch.entry028387620.tree
  pivot := 1
  outgoing := false
  threshold := 3
  strong := fun t h => by exact @m028387620v1Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 1 false (by exact @PortBatch.case028387620) R law room
    · exact m028387620v1Instrong t h R law (by omega)

def g76 : Edges 11 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,6), (4,7), (8,4), (9,0), (10,0)]

theorem boundg76 : Universal (edge g76) 16 :=
  LeafCertificates.relabel g76 PortBatch.g337 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg337) (by decide)

private def m028387620v2Outmap : Fin 16 → Fin 4 ⊕ (Fin 11 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
private theorem m028387620v2Outforward (t : ℕ) (h : 5≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387620.tree) 2 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=2) (L:=edge g21) (F:=edge g76) ⟨m028387620v2Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg21) (by exact @boundg76) t R law
  rw [Fintype.card_fin]; omega

private theorem m028387620v2Outstrong (t : ℕ) (h : 5≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387620.tree) 2 true t) (29+2*t) := by exact @m028387620v2Outforward t h
noncomputable def m028387620v2Out : MixedBranch.Entry where
  id := "c16-028387620"
  G := PortBatch.entry028387620.tree
  pivot := 2
  outgoing := true
  threshold := 5
  strong := fun t h => by exact @m028387620v2Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case028387620) R law room
    · exact m028387620v2Outstrong t h R law (by omega)

def g77 : Edges 14 := [(0,1), (0,8), (1,7), (2,1), (3,2), (4,2), (5,2), (6,2), (12,0), (13,0)]

theorem boundg77 : Universal (edge g77) 15 :=
  LeafCertificates.relabel g77 PortBatch.g292 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg292) (by decide)

private def m028387620v9Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028387620v9Outforward (t : ℕ) (h : 1≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387620.tree) 9 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=9) (L:=edge g0) (F:=edge g77) ⟨m028387620v9Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg77) t R law
  rw [Fintype.card_fin]; omega

private theorem m028387620v9Outstrong (t : ℕ) (h : 1≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387620.tree) 9 true t) (29+2*t) := by exact @m028387620v9Outforward t h
noncomputable def m028387620v9Out : MixedBranch.Entry where
  id := "c16-028387620"
  G := PortBatch.entry028387620.tree
  pivot := 9
  outgoing := true
  threshold := 1
  strong := fun t h => by exact @m028387620v9Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 9 true (by exact @PortBatch.case028387620) R law room
    · exact m028387620v9Outstrong t h R law (by omega)

def g78 : Edges 13 := [(0,6), (1,0), (2,1), (3,1), (4,1), (5,1), (8,7), (8,9), (8,10), (11,8), (12,8)]

def g79 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (5,1)]

theorem boundg79 : Universal (edge g79) 9 :=
  LeafCertificates.relabel g79 PortBatch.g379 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg78 : Universal (edge g78) 16 :=
  combine_pieces g78 g71 g79 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 9 (by exact @boundg71) (by exact @boundg79) (by decide) (by decide)

private def m028387621v0Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1]).get
private theorem m028387621v0Outforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387621.tree) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g30) (F:=edge g78) ⟨m028387621v0Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg30) (by exact @boundg78) t R law
  rw [Fintype.card_fin]; omega

private theorem m028387621v0Outstrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387621.tree) 0 true t) (29+2*t) := by exact @m028387621v0Outforward t h
noncomputable def m028387621v0Out : MixedBranch.Entry where
  id := "c16-028387621"
  G := PortBatch.entry028387621.tree
  pivot := 0
  outgoing := true
  threshold := 3
  strong := fun t h => by exact @m028387621v0Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case028387621) R law room
    · exact m028387621v0Outstrong t h R law (by omega)

def g80 : Edges 14 := [(0,12), (0,13), (1,2), (1,3), (1,4), (1,5), (6,0), (6,7), (7,10), (7,11), (8,7), (9,7)]

def g81 : Edges 9 := [(0,7), (0,8), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2)]

theorem boundg81 : Universal (edge g81) 13 :=
  LeafCertificates.relabel g81 PortBatch.g388 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg388) (by decide)

theorem boundg80 : Universal (edge g80) 17 :=
  combine_pieces g80 g81 g16 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 8 (by exact @boundg81) (by exact @boundg16) (by decide) (by decide)

def g82 : Edges 16 := [(0,14), (0,15), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (7,1), (8,0), (8,9), (9,12), (9,13), (10,9), (11,9)]

private def m028387621v1Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028387621v1Inforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge g82) 1 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=1) (L:=edge g0) (F:=edge g80) ⟨m028387621v1Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg80) t R law
  rw [Fintype.card_fin]; omega

private theorem m028387621v1Instrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387621.tree) 1 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028387621.tree) (edge g82) 1 t (29+2*t) (by decide) (by exact @m028387621v1Inforward t h)
noncomputable def m028387621v1In : MixedBranch.Entry where
  id := "c16-028387621"
  G := PortBatch.entry028387621.tree
  pivot := 1
  outgoing := false
  threshold := 3
  strong := fun t h => by exact @m028387621v1Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 1 false (by exact @PortBatch.case028387621) R law room
    · exact m028387621v1Instrong t h R law (by omega)

def g83 : Edges 11 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,6), (7,4), (8,4), (9,0), (10,0)]

noncomputable def middle1grade : Fin 11 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g83) 15 4 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g83) middle1grade 15 4 7 {4}
    [(3,4,true,0), (5,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,true,0), (6,4,true,0), (7,4,false,0), (9,0,false,0), (10,0,false,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g83) (edge g0) middle1grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg0) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g84 : Edges 8 := [(0,1), (0,3), (1,2), (6,0), (7,0)]

def g85 : Edges 6 := [(0,1), (0,3), (1,2), (4,0), (5,0)]

theorem boundg85 : Universal (edge g85) 7 :=
  LeafCertificates.relabel g85 PortBatch.g116 ([1, 0, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

theorem boundg84 : Universal (edge g84) 8 :=
  combine_pieces g84 g85 g30 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5]).get
    7 2 (by exact @boundg85) (by exact @boundg30) (by decide) (by decide)

def g83p4 : Rule (edge g83) :=
  labelled_rule g83 g30 g84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inr (.inl 6), .inr (.inl 7)]).get
    2 8 (by exact @boundg30) (by exact @boundg84) (by decide) (by decide)

def g86 : Edges 10 := [(0,1), (1,2), (3,4), (3,5), (6,3), (7,3), (8,0), (9,0)]

def g87 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

def g88 : Edges 5 := [(0,1), (1,2), (3,0), (4,0)]

theorem boundg87 : Universal (edge g87) 7 :=
  LeafCertificates.relabel g87 g29 ([0, 3, 4, 1, 2]).get false (by decide) (by decide) (by exact @boundg29) (by decide)

theorem boundg88 : Universal (edge g88) 6 :=
  LeafCertificates.relabel g88 PortBatch.g245 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg86 : Universal (edge g86) 11 :=
  combine_pieces g86 g87 g88 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 6 (by exact @boundg87) (by exact @boundg88) (by decide) (by decide)

def g83p3 : Rule (edge g83) :=
  labelled_rule g83 g86 g18 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg86) (by exact @boundg18) (by decide) (by decide)

def g89 : Edges 10 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,6), (7,4), (8,0), (9,0)]

noncomputable def middle2grade : Fin 10 → ℕ := ([0, 0, 0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g89) 13 3 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g89) middle2grade 13 3 6 {4}
    [(3,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,true,0), (5,4,true,0), (6,4,true,0), (8,0,false,0), (9,0,false,0), (7,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g89) (edge g0) middle2grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg0) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g90 : Edges 7 := [(0,1), (3,2), (3,4), (3,5), (6,3)]

theorem boundg90 : Universal (edge g90) 7 :=
  LeafCertificates.relabel g90 PortPilot.g9 ([6, 0, 2, 1, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

def g89p0 : Rule (edge g89) :=
  labelled_rule g89 g30 g90 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg30) (by exact @boundg90) (by decide) (by decide)

def g91 : Edges 9 := [(0,1), (1,2), (3,4), (3,5), (6,3), (7,0), (8,0)]

def g92 : Edges 4 := [(0,1), (0,2), (3,0)]

theorem boundg92 : Universal (edge g92) 5 :=
  LeafCertificates.relabel g92 PortPilot.g16 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

theorem boundg91 : Universal (edge g91) 10 :=
  combine_pieces g91 g88 g92 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4]).get
    6 5 (by exact @boundg88) (by exact @boundg92) (by decide) (by decide)

def g89p3 : Rule (edge g89) :=
  labelled_rule g89 g91 g18 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg91) (by exact @boundg18) (by decide) (by decide)

def g89p4 : Rule (edge g89) :=
  labelled_rule g89 g0 g84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg0) (by exact @boundg84) (by decide) (by decide)

def g93 : Edges 9 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,6), (7,0), (8,0)]

def g94 : Edges 6 := [(0,1), (3,2), (3,4), (3,5)]

theorem boundg94 : Universal (edge g94) 6 :=
  LeafCertificates.relabel g94 PortPilot.g39 ([5, 0, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

def g93p0 : Rule (edge g93) :=
  labelled_rule g93 g30 g94 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg30) (by exact @boundg94) (by decide) (by decide)

def g93p4 : Rule (edge g93) :=
  labelled_rule g93 g18 g84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg18) (by exact @boundg84) (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 12 :=
  by_window ([g93p0, g93p4] : List (Rule (edge g93))).get 12 0 6 (by decide) (by decide)

def g89p7 : Rule (edge g89) :=
  labelled_rule g89 g18 g93 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg18) (by exact @boundg93) (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 13 :=
  ScoreSeed.by_scores ([g89p0, g89p3, g89p4, g89p7] : List (Rule (edge g89))).get 13 3 6 (by decide) middle2

def g83p7 : Rule (edge g83) :=
  labelled_rule g83 g18 g89 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg18) (by exact @boundg89) (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 15 :=
  ScoreSeed.by_scores ([g83p4, g83p3, g83p7] : List (Rule (edge g83))).get 15 4 7 (by decide) middle1

private def m028387621v2Outmap : Fin 16 → Fin 4 ⊕ (Fin 11 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
private theorem m028387621v2Outforward (t : ℕ) (h : 4≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387621.tree) 2 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=2) (L:=edge g21) (F:=edge g83) ⟨m028387621v2Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg21) (by exact @boundg83) t R law
  rw [Fintype.card_fin]; omega

private theorem m028387621v2Outstrong (t : ℕ) (h : 4≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387621.tree) 2 true t) (29+2*t) := by exact @m028387621v2Outforward t h
noncomputable def m028387621v2Out : MixedBranch.Entry where
  id := "c16-028387621"
  G := PortBatch.entry028387621.tree
  pivot := 2
  outgoing := true
  threshold := 4
  strong := fun t h => by exact @m028387621v2Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case028387621) R law room
    · exact m028387621v2Outstrong t h R law (by omega)

def g95 : Edges 13 := [(0,1), (0,8), (1,7), (2,1), (3,2), (4,2), (5,2), (6,2), (11,0), (12,0)]

theorem boundg95 : Universal (edge g95) 15 :=
  LeafCertificates.relabel g95 PortBatch.g384 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @PortBatch.boundg384) (by decide)

private def m028387621v9Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inr (.inl 11), .inr (.inl 12)]).get
private theorem m028387621v9Outforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387621.tree) 9 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=9) (L:=edge g30) (F:=edge g95) ⟨m028387621v9Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg30) (by exact @boundg95) t R law
  rw [Fintype.card_fin]; omega

private theorem m028387621v9Outstrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387621.tree) 9 true t) (29+2*t) := by exact @m028387621v9Outforward t h
noncomputable def m028387621v9Out : MixedBranch.Entry where
  id := "c16-028387621"
  G := PortBatch.entry028387621.tree
  pivot := 9
  outgoing := true
  threshold := 2
  strong := fun t h => by exact @m028387621v9Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 9 true (by exact @PortBatch.case028387621) R law room
    · exact m028387621v9Outstrong t h R law (by omega)

def g96 : Edges 13 := [(0,6), (1,0), (2,1), (3,1), (4,1), (5,1), (8,7), (8,9), (10,8), (11,8), (12,8)]

theorem boundg96 : Universal (edge g96) 16 :=
  LeafCertificates.relabel g96 PortBatch.g453 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @PortBatch.boundg453) (by decide)

private def m028387622v0Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1]).get
private theorem m028387622v0Outforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387622.tree) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g30) (F:=edge g96) ⟨m028387622v0Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg30) (by exact @boundg96) t R law
  rw [Fintype.card_fin]; omega

private theorem m028387622v0Outstrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387622.tree) 0 true t) (29+2*t) := by exact @m028387622v0Outforward t h
noncomputable def m028387622v0Out : MixedBranch.Entry where
  id := "c16-028387622"
  G := PortBatch.entry028387622.tree
  pivot := 0
  outgoing := true
  threshold := 3
  strong := fun t h => by exact @m028387622v0Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case028387622) R law room
    · exact m028387622v0Outstrong t h R law (by omega)

def g97 : Edges 14 := [(0,12), (0,13), (1,2), (1,3), (1,4), (1,5), (6,0), (6,7), (7,9), (7,10), (7,11), (8,7)]

def g98 : Edges 9 := [(0,7), (0,8), (1,0), (1,2), (2,4), (2,5), (2,6), (3,2)]

theorem boundg98 : Universal (edge g98) 13 :=
  LeafCertificates.relabel g98 PortBatch.g458 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg458) (by decide)

theorem boundg97 : Universal (edge g97) 17 :=
  combine_pieces g97 g98 g16 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 8 (by exact @boundg98) (by exact @boundg16) (by decide) (by decide)

def g99 : Edges 16 := [(0,14), (0,15), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (7,1), (8,0), (8,9), (9,11), (9,12), (9,13), (10,9)]

private def m028387622v1Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028387622v1Inforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge g99) 1 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=1) (L:=edge g0) (F:=edge g97) ⟨m028387622v1Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg97) t R law
  rw [Fintype.card_fin]; omega

private theorem m028387622v1Instrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387622.tree) 1 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028387622.tree) (edge g99) 1 t (29+2*t) (by decide) (by exact @m028387622v1Inforward t h)
noncomputable def m028387622v1In : MixedBranch.Entry where
  id := "c16-028387622"
  G := PortBatch.entry028387622.tree
  pivot := 1
  outgoing := false
  threshold := 3
  strong := fun t h => by exact @m028387622v1Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 1 false (by exact @PortBatch.case028387622) R law room
    · exact m028387622v1Instrong t h R law (by omega)

def g100 : Edges 11 := [(0,1), (0,3), (1,2), (4,3), (4,5), (6,4), (7,4), (8,4), (9,0), (10,0)]

theorem boundg100 : Universal (edge g100) 15 :=
  LeafCertificates.relabel g100 PortBatch.g469 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg469) (by decide)

private def m028387622v2Outmap : Fin 16 → Fin 4 ⊕ (Fin 11 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
private theorem m028387622v2Outforward (t : ℕ) (h : 4≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387622.tree) 2 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=2) (L:=edge g21) (F:=edge g100) ⟨m028387622v2Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg21) (by exact @boundg100) t R law
  rw [Fintype.card_fin]; omega

private theorem m028387622v2Outstrong (t : ℕ) (h : 4≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387622.tree) 2 true t) (29+2*t) := by exact @m028387622v2Outforward t h
noncomputable def m028387622v2Out : MixedBranch.Entry where
  id := "c16-028387622"
  G := PortBatch.entry028387622.tree
  pivot := 2
  outgoing := true
  threshold := 4
  strong := fun t h => by exact @m028387622v2Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case028387622) R law room
    · exact m028387622v2Outstrong t h R law (by omega)

def g101 : Edges 12 := [(0,1), (0,8), (1,7), (2,1), (3,2), (4,2), (5,2), (6,2), (10,0), (11,0)]

def g102 : Edges 11 := [(0,1), (0,8), (1,7), (2,1), (3,2), (4,2), (5,2), (6,2), (9,0), (10,0)]

theorem boundg102 : Universal (edge g102) 15 :=
  LeafCertificates.relabel g102 PortBatch.g293 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg293) (by decide)

theorem boundg101 : Universal (edge g101) 15 :=
  combine_pieces g101 g102 g0 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inl 9, .inl 10]).get
    15 1 (by exact @boundg102) (by exact @boundg0) (by decide) (by decide)

private def m028387622v9Outmap : Fin 16 → Fin 3 ⊕ (Fin 12 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inr (.inl 10), .inr (.inl 11)]).get
private theorem m028387622v9Outforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387622.tree) 9 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=9) (L:=edge g13) (F:=edge g101) ⟨m028387622v9Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg13) (by exact @boundg101) t R law
  rw [Fintype.card_fin]; omega

private theorem m028387622v9Outstrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028387622.tree) 9 true t) (29+2*t) := by exact @m028387622v9Outforward t h
noncomputable def m028387622v9Out : MixedBranch.Entry where
  id := "c16-028387622"
  G := PortBatch.entry028387622.tree
  pivot := 9
  outgoing := true
  threshold := 3
  strong := fun t h => by exact @m028387622v9Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 9 true (by exact @PortBatch.case028387622) R law room
    · exact m028387622v9Outstrong t h R law (by omega)

def g103 : Edges 14 := [(0,6), (1,0), (1,2), (1,3), (1,4), (1,5), (8,7), (8,11), (8,12), (9,8), (10,8)]

def g104 : Edges 7 := [(1,0), (1,4), (1,5), (2,1), (3,1)]

theorem boundg104 : Universal (edge g104) 9 :=
  LeafCertificates.relabel g104 PortBatch.g425 ([1, 2, 5, 6, 3, 4, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg425) (by decide)

theorem boundg103 : Universal (edge g103) 16 :=
  combine_pieces g103 g2 g104 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 9 (by exact @boundg2) (by exact @boundg104) (by decide) (by decide)

def g105 : Edges 16 := [(0,1), (0,8), (0,15), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (9,8), (9,12), (9,13), (10,9), (11,9), (14,0)]

private def m028388366v0Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
private theorem m028388366v0Inforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge g105) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g0) (F:=edge g103) ⟨m028388366v0Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg103) t R law
  rw [Fintype.card_fin]; omega

private theorem m028388366v0Instrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028388366.tree) 0 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028388366.tree) (edge g105) 0 t (29+2*t) (by decide) (by exact @m028388366v0Inforward t h)
noncomputable def m028388366v0In : MixedBranch.Entry where
  id := "c16-028388366"
  G := PortBatch.entry028388366.tree
  pivot := 0
  outgoing := false
  threshold := 2
  strong := fun t h => by exact @m028388366v0Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 false (by exact @PortBatch.case028388366) R law room
    · exact m028388366v0Instrong t h R law (by omega)

def g106 : Edges 14 := [(0,12), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7), (7,8), (7,9), (10,7), (11,7), (13,0)]

def g107 : Edges 9 := [(0,7), (1,0), (1,2), (2,3), (2,4), (5,2), (6,2), (8,0)]

theorem boundg107 : Universal (edge g107) 12 :=
  LeafCertificates.relabel g107 PortBatch.g423 ([0, 2, 3, 6, 7, 4, 5, 8, 1]).get true (by decide) (by decide) (by exact @PortBatch.boundg423) (by decide)

theorem boundg106 : Universal (edge g106) 17 :=
  combine_pieces g106 g107 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 8 (by exact @boundg107) (by exact @boundg6) (by decide) (by decide)

private def m028388366v1Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028388366v1Outforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028388366.tree) 1 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=1) (L:=edge g0) (F:=edge g106) ⟨m028388366v1Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg106) t R law
  rw [Fintype.card_fin]; omega

private theorem m028388366v1Outstrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028388366.tree) 1 true t) (29+2*t) := by exact @m028388366v1Outforward t h
noncomputable def m028388366v1Out : MixedBranch.Entry where
  id := "c16-028388366"
  G := PortBatch.entry028388366.tree
  pivot := 1
  outgoing := true
  threshold := 3
  strong := fun t h => by exact @m028388366v1Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 1 true (by exact @PortBatch.case028388366) R law room
    · exact m028388366v1Outstrong t h R law (by omega)

def g108 : Edges 13 := [(0,1), (0,8), (0,12), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (11,0)]

def g109 : Edges 11 := [(0,1), (0,8), (0,10), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (9,0)]

noncomputable def middle3grade : Fin 11 → ℕ := ([0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g109) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g109) middle3grade 17 7 9 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (8,0,true,0), (10,0,true,0), (6,2,true,0), (7,1,true,0), (9,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g109) (edge g0) middle3grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg0) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g110 : Edges 10 := [(0,1), (0,7), (0,9), (1,6), (8,0)]

def g111 : Edges 6 := [(0,1), (0,3), (0,5), (1,2), (4,0)]

theorem boundg111 : Universal (edge g111) 8 :=
  LeafCertificates.relabel g111 PortPilot.g62 ([1, 0, 5, 2, 4, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg62) (by decide)

theorem boundg110 : Universal (edge g110) 10 :=
  combine_pieces g110 g111 g21 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg111) (by exact @boundg21) (by decide) (by decide)

def g109p2 : Rule (edge g109) :=
  labelled_rule g109 g18 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg18) (by exact @boundg110) (by decide) (by decide)

def g112 : Edges 9 := [(0,6), (0,8), (1,2), (1,3), (1,4), (1,5), (7,0)]

def g113 : Edges 4 := [(0,1), (0,3), (2,0)]

theorem boundg113 : Universal (edge g113) 5 :=
  LeafCertificates.relabel g113 g92 ([0, 1, 3, 2]).get false (by decide) (by decide) (by exact @boundg92) (by decide)

theorem boundg112 : Universal (edge g112) 10 :=
  combine_pieces g112 g16 g113 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3]).get
    8 5 (by exact @boundg16) (by exact @boundg113) (by decide) (by decide)

def g109p1 : Rule (edge g109) :=
  labelled_rule g109 g112 g0 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8]).get
    10 1 (by exact @boundg112) (by exact @boundg0) (by decide) (by decide)

def g114 : Edges 10 := [(0,1), (0,7), (0,9), (1,6), (2,1), (2,3), (2,4), (2,5), (8,0)]

noncomputable def middle4grade : Fin 10 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g114) 15 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g114) middle4grade 15 6 8 {0}
    [(1,0,true,0), (7,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (9,0,true,0), (6,1,true,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g114) (edge g0) middle4grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg0) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g115 : Edges 9 := [(0,1), (0,6), (0,8), (1,5), (7,0)]

theorem boundg115 : Universal (edge g115) 9 :=
  LeafCertificates.relabel g115 PortBatch.g530 ([0, 1, 4, 5, 6, 2, 3, 7, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg530) (by decide)

def g114p2 : Rule (edge g114) :=
  labelled_rule g114 g18 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg18) (by exact @boundg115) (by decide) (by decide)

def g116 : Edges 8 := [(0,5), (0,7), (1,2), (1,3), (1,4), (6,0)]

theorem boundg116 : Universal (edge g116) 9 :=
  LeafCertificates.relabel g116 PortBatch.g374 ([0, 1, 2, 3, 4, 6, 5, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg374) (by decide)

def g114p1 : Rule (edge g114) :=
  labelled_rule g114 g116 g0 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7]).get
    9 1 (by exact @boundg116) (by exact @boundg0) (by decide) (by decide)

def g117 : Edges 9 := [(0,1), (0,6), (0,8), (1,5), (2,1), (2,3), (2,4), (7,0)]

noncomputable def middle5grade : Fin 9 → ℕ := ([6, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g117) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g117) middle5grade 13 5 6 {0}
    [(1,0,true,0), (6,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (8,0,true,0), (5,1,true,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g117) (edge g0) middle5grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg0) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g118 : Edges 7 := [(0,4), (1,0), (1,2), (1,3)]

theorem boundg118 : Universal (edge g118) 7 :=
  LeafCertificates.relabel g118 PortBatch.g502 ([1, 0, 3, 6, 2, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg502) (by decide)

def g117p0 : Rule (edge g117) :=
  labelled_rule g117 g0 g118 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg0) (by exact @boundg118) (by decide) (by decide)

def g119 : Edges 7 := [(0,4), (0,6), (1,2), (1,3), (5,0)]

def g120 : Edges 3 := [(0,1), (0,2)]

theorem boundg120 : Universal (edge g120) 4 :=
  LeafCertificates.relabel g120 PortPilot.g36 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg119 : Universal (edge g119) 8 :=
  combine_pieces g119 g113 g120 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3]).get
    5 4 (by exact @boundg113) (by exact @boundg120) (by decide) (by decide)

def g117p1 : Rule (edge g117) :=
  labelled_rule g117 g119 g0 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg119) (by exact @boundg0) (by decide) (by decide)

def g121 : Edges 8 := [(0,1), (0,5), (0,7), (1,4), (6,0)]

theorem boundg121 : Universal (edge g121) 8 :=
  LeafCertificates.relabel g121 PortBatch.g496 ([0, 1, 4, 5, 2, 3, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg496) (by decide)

def g117p2 : Rule (edge g117) :=
  labelled_rule g117 g18 g121 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg18) (by exact @boundg121) (by decide) (by decide)

def g122 : Edges 8 := [(0,1), (0,5), (0,7), (1,4), (2,1), (2,3), (6,0)]

noncomputable def middle6grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g122) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g122) middle6grade 10 4 5 {0}
    [(1,0,true,0), (5,0,true,0), (2,1,false,0), (3,2,true,0), (7,0,true,0), (4,1,true,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g122) (edge g0) middle6grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg0) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g123 : Edges 6 := [(0,3), (1,0), (1,2)]

theorem boundg123 : Universal (edge g123) 6 :=
  LeafCertificates.relabel g123 PortBatch.g111 ([2, 0, 1, 5, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg111) (by decide)

def g122p0 : Rule (edge g122) :=
  labelled_rule g122 g0 g123 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg0) (by exact @boundg123) (by decide) (by decide)

def g124 : Edges 6 := [(0,3), (0,5), (1,2), (4,0)]

theorem boundg124 : Universal (edge g124) 6 :=
  LeafCertificates.relabel g124 PortPilot.g15 ([1, 5, 0, 2, 4, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg15) (by decide)

def g122p1 : Rule (edge g122) :=
  labelled_rule g122 g124 g0 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg124) (by exact @boundg0) (by decide) (by decide)

def g125 : Edges 7 := [(0,1), (0,4), (0,6), (1,3), (5,0)]

theorem boundg125 : Universal (edge g125) 8 :=
  combine_pieces g125 g111 g0 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg111) (by exact @boundg0) (by decide) (by decide)

def g122p2 : Rule (edge g122) :=
  labelled_rule g122 g18 g125 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg18) (by exact @boundg125) (by decide) (by decide)

def g126 : Edges 7 := [(0,1), (0,4), (0,6), (1,3), (2,1), (5,0)]

theorem boundg126 : Universal (edge g126) 9 :=
  LeafCertificates.relabel g126 PortBatch.g942 ([1, 0, 6, 5, 2, 4, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg942) (by decide)

def g122p3 : Rule (edge g122) :=
  labelled_rule g122 g126 g18 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg126) (by exact @boundg18) (by decide) (by decide)

theorem boundg122 : Universal (edge g122) 10 :=
  ScoreSeed.by_scores ([g122p0, g122p1, g122p2, g122p3] : List (Rule (edge g122))).get 10 4 5 (by decide) middle6

def g117p3 : Rule (edge g117) :=
  labelled_rule g117 g122 g18 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg122) (by exact @boundg18) (by decide) (by decide)

theorem boundg117 : Universal (edge g117) 13 :=
  ScoreSeed.by_scores ([g117p0, g117p1, g117p2, g117p3] : List (Rule (edge g117))).get 13 5 6 (by decide) middle5

def g114p3 : Rule (edge g114) :=
  labelled_rule g114 g117 g18 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 0 (by exact @boundg117) (by exact @boundg18) (by decide) (by decide)

theorem boundg114 : Universal (edge g114) 15 :=
  ScoreSeed.by_scores ([g114p2, g114p1, g114p3] : List (Rule (edge g114))).get 15 6 8 (by decide) middle4

def g109p3 : Rule (edge g109) :=
  labelled_rule g109 g114 g18 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 0 (by exact @boundg114) (by exact @boundg18) (by decide) (by decide)

theorem boundg109 : Universal (edge g109) 17 :=
  ScoreSeed.by_scores ([g109p2, g109p1, g109p3] : List (Rule (edge g109))).get 17 7 9 (by decide) middle3

theorem boundg108 : Universal (edge g108) 17 :=
  combine_pieces g108 g109 g30 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10]).get
    17 2 (by exact @boundg109) (by exact @boundg30) (by decide) (by decide)

private def m028388366v9Inmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
private theorem m028388366v9Inforward (t : ℕ) (h : 4≤t) : Universal (LeafTransfer.Add (edge g105) 9 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=9) (L:=edge g30) (F:=edge g108) ⟨m028388366v9Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg30) (by exact @boundg108) t R law
  rw [Fintype.card_fin]; omega

private theorem m028388366v9Instrong (t : ℕ) (h : 4≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028388366.tree) 9 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028388366.tree) (edge g105) 9 t (29+2*t) (by decide) (by exact @m028388366v9Inforward t h)
noncomputable def m028388366v9In : MixedBranch.Entry where
  id := "c16-028388366"
  G := PortBatch.entry028388366.tree
  pivot := 9
  outgoing := false
  threshold := 4
  strong := fun t h => by exact @m028388366v9Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 9 false (by exact @PortBatch.case028388366) R law room
    · exact m028388366v9Instrong t h R law (by omega)

def g127 : Edges 14 := [(0,6), (1,0), (1,2), (1,3), (1,4), (1,5), (8,7), (8,10), (8,11), (8,12), (9,8)]

theorem boundg127 : Universal (edge g127) 16 :=
  LeafCertificates.relabel g127 PortBatch.g506 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @PortBatch.boundg506) (by decide)

def g128 : Edges 16 := [(0,1), (0,8), (0,15), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (9,8), (9,11), (9,12), (9,13), (10,9), (14,0)]

private def m028388367v0Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
private theorem m028388367v0Inforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge g128) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g0) (F:=edge g127) ⟨m028388367v0Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg127) t R law
  rw [Fintype.card_fin]; omega

private theorem m028388367v0Instrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028388367.tree) 0 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028388367.tree) (edge g128) 0 t (29+2*t) (by decide) (by exact @m028388367v0Inforward t h)
noncomputable def m028388367v0In : MixedBranch.Entry where
  id := "c16-028388367"
  G := PortBatch.entry028388367.tree
  pivot := 0
  outgoing := false
  threshold := 2
  strong := fun t h => by exact @m028388367v0Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 false (by exact @PortBatch.case028388367) R law room
    · exact m028388367v0Instrong t h R law (by omega)

def g129 : Edges 14 := [(0,12), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7), (7,8), (9,7), (10,7), (11,7), (13,0)]

def g130 : Edges 9 := [(0,7), (1,0), (1,2), (2,3), (4,2), (5,2), (6,2), (8,0)]

theorem boundg130 : Universal (edge g130) 13 :=
  LeafCertificates.relabel g130 PortBatch.g362 ([0, 2, 3, 7, 4, 5, 6, 8, 1]).get true (by decide) (by decide) (by exact @PortBatch.boundg362) (by decide)

theorem boundg129 : Universal (edge g129) 17 :=
  combine_pieces g129 g130 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 8 (by exact @boundg130) (by exact @boundg6) (by decide) (by decide)

private def m028388367v1Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028388367v1Outforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028388367.tree) 1 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=1) (L:=edge g0) (F:=edge g129) ⟨m028388367v1Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg129) t R law
  rw [Fintype.card_fin]; omega

private theorem m028388367v1Outstrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028388367.tree) 1 true t) (29+2*t) := by exact @m028388367v1Outforward t h
noncomputable def m028388367v1Out : MixedBranch.Entry where
  id := "c16-028388367"
  G := PortBatch.entry028388367.tree
  pivot := 1
  outgoing := true
  threshold := 3
  strong := fun t h => by exact @m028388367v1Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 1 true (by exact @PortBatch.case028388367) R law room
    · exact m028388367v1Outstrong t h R law (by omega)

def g131 : Edges 14 := [(0,1), (0,8), (0,13), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (12,0)]

theorem boundg131 : Universal (edge g131) 17 :=
  combine_pieces g131 g109 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inl 9, .inl 10]).get
    17 3 (by exact @boundg109) (by exact @boundg13) (by decide) (by decide)

private def m028388367v9Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028388367v9Inforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge g128) 9 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=9) (L:=edge g0) (F:=edge g131) ⟨m028388367v9Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg131) t R law
  rw [Fintype.card_fin]; omega

private theorem m028388367v9Instrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028388367.tree) 9 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028388367.tree) (edge g128) 9 t (29+2*t) (by decide) (by exact @m028388367v9Inforward t h)
noncomputable def m028388367v9In : MixedBranch.Entry where
  id := "c16-028388367"
  G := PortBatch.entry028388367.tree
  pivot := 9
  outgoing := false
  threshold := 3
  strong := fun t h => by exact @m028388367v9Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 9 false (by exact @PortBatch.case028388367) R law room
    · exact m028388367v9Instrong t h R law (by omega)

def g132 : Edges 14 := [(0,6), (1,0), (1,2), (1,3), (1,4), (1,5), (8,7), (8,9), (8,10), (8,11), (8,12)]

def g133 : Edges 7 := [(1,0), (1,2), (1,3), (1,4), (1,5)]

def g134 : Edges 6 := [(1,0), (1,2), (1,3), (1,4), (1,5)]

def g135 : Edges 5 := []

theorem boundg135 : Universal (edge g135) 5 :=
  linear g135 ([0, 1, 2, 3, 4]).get (by decide) (by decide)

def g134p1 : Rule (edge g134) :=
  labelled_rule g134 g18 g135 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg18) (by exact @boundg135) (by decide) (by decide)

theorem boundg134 : Universal (edge g134) 10 :=
  by_window ([g134p1] : List (Rule (edge g134))).get 10 0 5 (by decide) (by decide)

theorem boundg133 : Universal (edge g133) 10 :=
  combine_pieces g133 g134 g0 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    10 1 (by exact @boundg134) (by exact @boundg0) (by decide) (by decide)

theorem boundg132 : Universal (edge g132) 17 :=
  combine_pieces g132 g2 g133 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 10 (by exact @boundg2) (by exact @boundg133) (by decide) (by decide)

def g136 : Edges 16 := [(0,1), (0,8), (0,15), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (9,8), (9,10), (9,11), (9,12), (9,13), (14,0)]

private def m028388368v0Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
private theorem m028388368v0Inforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge g136) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g0) (F:=edge g132) ⟨m028388368v0Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg132) t R law
  rw [Fintype.card_fin]; omega

private theorem m028388368v0Instrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028388368.tree) 0 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry028388368.tree) (edge g136) 0 t (29+2*t) (by decide) (by exact @m028388368v0Inforward t h)
noncomputable def m028388368v0In : MixedBranch.Entry where
  id := "c16-028388368"
  G := PortBatch.entry028388368.tree
  pivot := 0
  outgoing := false
  threshold := 3
  strong := fun t h => by exact @m028388368v0Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 false (by exact @PortBatch.case028388368) R law room
    · exact m028388368v0Instrong t h R law (by omega)

def g137 : Edges 14 := [(0,12), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7), (8,7), (9,7), (10,7), (11,7), (13,0)]

def g138 : Edges 9 := [(0,7), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (8,0)]

theorem boundg138 : Universal (edge g138) 14 :=
  LeafCertificates.relabel g138 PortBatch.g532 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg532) (by decide)

theorem boundg137 : Universal (edge g137) 17 :=
  combine_pieces g137 g138 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 8 (by exact @boundg138) (by exact @boundg6) (by decide) (by decide)

private def m028388368v1Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m028388368v1Outforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028388368.tree) 1 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=1) (L:=edge g0) (F:=edge g137) ⟨m028388368v1Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg137) t R law
  rw [Fintype.card_fin]; omega

private theorem m028388368v1Outstrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry028388368.tree) 1 true t) (29+2*t) := by exact @m028388368v1Outforward t h
noncomputable def m028388368v1Out : MixedBranch.Entry where
  id := "c16-028388368"
  G := PortBatch.entry028388368.tree
  pivot := 1
  outgoing := true
  threshold := 3
  strong := fun t h => by exact @m028388368v1Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 1 true (by exact @PortBatch.case028388368) R law room
    · exact m028388368v1Outstrong t h R law (by omega)

def g139 : Edges 13 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,0), (8,9), (8,12), (10,9), (11,9)]

def g140 : Edges 4 := [(1,0), (2,0)]

def g141 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (6,5)]

theorem boundg140 : Universal (edge g140) 4 :=
  LeafCertificates.relabel g140 PortBatch.g550 ([1, 2, 3, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

def g142 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

def g143 : Edges 2 := [(1,0)]

theorem boundg142 : Universal (edge g142) 8 :=
  LeafCertificates.relabel g142 PortBatch.g33 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

theorem boundg143 : Universal (edge g143) 2 :=
  LeafCertificates.relabel g143 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

theorem boundg141 : Universal (edge g141) 8 :=
  combine_pieces g141 g142 g143 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    8 2 (by exact @boundg142) (by exact @boundg143) (by decide) (by decide)

noncomputable def a0roles : Fin 13 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 7 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g139) :=
  PortOrder.labelled g139 (PortOrder.four 0 4 7 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 11 8 0)
    (PortOrder.forests g18 g140 g141 g18) (PortOrder.four_bounds g18 g140 g141 g18 (by exact @boundg18) (by exact @boundg140) (by exact @boundg141) (by exact @boundg18))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g139.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g18 g140 g141 g18) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg139 : Universal (edge g139) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g139))).get ([a0] : List (PortOrder.Rule (edge g139))).get 24 12 (by decide) (by decide) (by decide)

private def m124415561v8Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
private theorem m124415561v8Outforward (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry124415561.tree) 8 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=8) (L:=edge g30) (F:=edge g139) ⟨m124415561v8Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg30) (by exact @boundg139) t R law
  rw [Fintype.card_fin]; omega

private theorem m124415561v8Outstrong (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry124415561.tree) 8 true t) (29+2*t) := by exact @m124415561v8Outforward t h
noncomputable def m124415561v8Out : MixedBranch.Entry where
  id := "c16-124415561"
  G := PortBatch.entry124415561.tree
  pivot := 8
  outgoing := true
  threshold := 11
  strong := fun t h => by exact @m124415561v8Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 8 true (by exact @PortBatch.case124415561) R law room
    · exact m124415561v8Outstrong t h R law (by omega)

def g144 : Edges 14 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12)]

def g145 : Edges 13 := [(1,0), (2,1), (2,3), (4,3), (5,3), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11)]

def g146 : Edges 9 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7)]

def g147 : Edges 4 := [(1,0), (1,2), (3,0)]

def g148 : Edges 8 := [(1,0), (2,1), (5,0), (5,6), (7,6)]

def g149 : Edges 6 := [(1,0), (2,1), (3,0), (3,4), (5,4)]

def g150 : Edges 4 := [(1,0), (1,2), (3,2)]

theorem boundg150 : Universal (edge g150) 4 :=
  LeafCertificates.relabel g150 PortBatch.g8 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g149p1 : Rule (edge g149) :=
  labelled_rule g149 g0 g150 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg0) (by exact @boundg150) (by decide) (by decide)

def g151 : Edges 5 := [(1,0), (2,1), (4,3)]

theorem boundg151 : Universal (edge g151) 5 :=
  LeafCertificates.relabel g151 PortPilot.g21 ([2, 1, 3, 0, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg21) (by decide)

def g149p3 : Rule (edge g149) :=
  labelled_rule g149 g18 g151 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg18) (by exact @boundg151) (by decide) (by decide)

theorem boundg149 : Universal (edge g149) 8 :=
  by_window ([g149p1, g149p3] : List (Rule (edge g149))).get 8 0 4 (by decide) (by decide)

theorem boundg148 : Universal (edge g148) 8 :=
  combine_pieces g148 g149 g30 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg149) (by exact @boundg30) (by decide) (by decide)

def g146p3 : Rule (edge g146) :=
  labelled_rule g146 g148 g18 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg148) (by exact @boundg18) (by decide) (by decide)

def g152 : Edges 4 := [(0,1), (2,1), (3,1)]

theorem boundg152 : Universal (edge g152) 6 :=
  LeafCertificates.relabel g152 PortPilot.g40 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g146p1 : Rule (edge g146) :=
  labelled_rule g146 g152 g150 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    6 4 (by exact @boundg152) (by exact @boundg150) (by decide) (by decide)

theorem boundg146 : Universal (edge g146) 12 :=
  by_window ([g146p3, g146p1] : List (Rule (edge g146))).get 12 6 0 (by decide) (by decide)

theorem boundg147 : Universal (edge g147) 4 :=
  LeafCertificates.relabel g147 g150 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @boundg150) (by decide)

theorem boundg145 : Universal (edge g145) 13 :=
  combine_pieces g145 g146 g147 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg146) (by exact @boundg147) (by decide) (by decide)

def g144p6 : Rule (edge g144) :=
  labelled_rule g144 g18 g145 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg18) (by exact @boundg145) (by decide) (by decide)

theorem boundg144 : Universal (edge g144) 26 :=
  by_window ([g144p6] : List (Rule (edge g144))).get 26 0 13 (by decide) (by decide)

private def m125393889v13Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0, .inr (.inl 13)]).get
private theorem m125393889v13Outforward (t : ℕ) (h : 12≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125393889.tree) 13 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=13) (L:=edge g0) (F:=edge g144) ⟨m125393889v13Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg144) t R law
  rw [Fintype.card_fin]; omega

private theorem m125393889v13Outstrong (t : ℕ) (h : 12≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125393889.tree) 13 true t) (29+2*t) := by exact @m125393889v13Outforward t h
noncomputable def m125393889v13Out : MixedBranch.Entry where
  id := "c16-125393889"
  G := PortBatch.entry125393889.tree
  pivot := 13
  outgoing := true
  threshold := 12
  strong := fun t h => by exact @m125393889v13Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 13 true (by exact @PortBatch.case125393889) R law room
    · exact m125393889v13Outstrong t h R law (by omega)

def g153 : Edges 14 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,0), (9,10), (11,10), (12,11), (13,10)]

noncomputable def middle7grade : Fin 14 → ℕ := ([12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g153) 25 11 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g153) middle7grade 25 11 12 {0}
    [(1,0,false,0), (6,0,false,0), (9,0,false,0), (2,1,false,0), (7,6,true,0), (10,9,true,0), (3,2,true,0), (8,7,false,0), (11,10,false,0), (13,10,false,0), (4,3,false,0), (5,3,false,0), (12,11,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g153) (edge g0) middle7grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg0) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g154 : Edges 13 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (10,9), (11,10), (12,9)]

def g155 : Edges 4 := [(1,0), (2,1), (3,0)]

theorem boundg155 : Universal (edge g155) 4 :=
  LeafCertificates.relabel g155 PortPilot.g29 ([1, 0, 3, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

theorem boundg154 : Universal (edge g154) 13 :=
  combine_pieces g154 g146 g155 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 4 (by exact @boundg146) (by exact @boundg155) (by decide) (by decide)

def g153p9 : Rule (edge g153) :=
  labelled_rule g153 g18 g154 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg18) (by exact @boundg154) (by decide) (by decide)

def g156 : Edges 13 := [(1,0), (1,2), (3,2), (4,2), (5,6), (7,6), (8,9), (10,9), (11,10), (12,9)]

def g157 : Edges 5 := [(1,0), (1,2), (3,2), (4,2)]

def g158 : Edges 8 := [(0,1), (2,1), (3,4), (5,4), (6,5), (7,4)]

theorem boundg157 : Universal (edge g157) 8 :=
  LeafCertificates.relabel g157 g142 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg142) (by decide)

def g159 : Edges 5 := [(0,1), (2,1), (3,2), (4,1)]

def g160 : Edges 3 := [(0,1), (2,1)]

theorem boundg159 : Universal (edge g159) 7 :=
  LeafCertificates.relabel g159 PortPilot.g64 ([2, 1, 0, 4, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg160 : Universal (edge g160) 4 :=
  LeafCertificates.relabel g160 g120 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg120) (by decide)

theorem boundg158 : Universal (edge g158) 9 :=
  combine_pieces g158 g159 g160 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg159) (by exact @boundg160) (by decide) (by decide)

theorem boundg156 : Universal (edge g156) 14 :=
  combine_pieces g156 g157 g158 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    8 9 (by exact @boundg157) (by exact @boundg158) (by decide) (by decide)

def g153p0 : Rule (edge g153) :=
  labelled_rule g153 g156 g18 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg156) (by exact @boundg18) (by decide) (by decide)

theorem boundg153 : Universal (edge g153) 25 :=
  ScoreSeed.by_scores ([g153p9, g153p0] : List (Rule (edge g153))).get 25 11 12 (by decide) middle7

private def m125393898v8Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m125393898v8Outforward (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125393898.tree) 8 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=8) (L:=edge g0) (F:=edge g153) ⟨m125393898v8Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg153) t R law
  rw [Fintype.card_fin]; omega

private theorem m125393898v8Outstrong (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125393898.tree) 8 true t) (29+2*t) := by exact @m125393898v8Outforward t h
noncomputable def m125393898v8Out : MixedBranch.Entry where
  id := "c16-125393898"
  G := PortBatch.entry125393898.tree
  pivot := 8
  outgoing := true
  threshold := 11
  strong := fun t h => by exact @m125393898v8Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 8 true (by exact @PortBatch.case125393898) R law room
    · exact m125393898v8Outstrong t h R law (by omega)

def g161 : Edges 14 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (11,12), (13,12)]

theorem boundg161 : Universal (edge g161) 25 :=
  LeafCertificates.relabel g161 g153 ([0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg153) (by decide)

private def m125393898v13Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0, .inr (.inl 13)]).get
private theorem m125393898v13Outforward (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125393898.tree) 13 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=13) (L:=edge g0) (F:=edge g161) ⟨m125393898v13Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg161) t R law
  rw [Fintype.card_fin]; omega

private theorem m125393898v13Outstrong (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125393898.tree) 13 true t) (29+2*t) := by exact @m125393898v13Outforward t h
noncomputable def m125393898v13Out : MixedBranch.Entry where
  id := "c16-125393898"
  G := PortBatch.entry125393898.tree
  pivot := 13
  outgoing := true
  threshold := 11
  strong := fun t h => by exact @m125393898v13Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 13 true (by exact @PortBatch.case125393898) R law room
    · exact m125393898v13Outstrong t h R law (by omega)

def g162 : Edges 14 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12)]

def g163 : Edges 13 := [(1,0), (2,1), (3,2), (3,4), (3,5), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11)]

def g164 : Edges 9 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7)]

def g165 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,6), (7,6)]

def g166 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg166 : Universal (edge g166) 7 :=
  LeafCertificates.relabel g166 g159 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @boundg159) (by decide)

theorem boundg165 : Universal (edge g165) 9 :=
  combine_pieces g165 g166 g160 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    7 4 (by exact @boundg166) (by exact @boundg160) (by decide) (by decide)

def g164p0 : Rule (edge g164) :=
  labelled_rule g164 g165 g18 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @boundg165) (by exact @boundg18) (by decide) (by decide)

def g167 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg167 : Universal (edge g167) 6 :=
  LeafCertificates.relabel g167 g152 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg152) (by decide)

def g164p1 : Rule (edge g164) :=
  labelled_rule g164 g167 g150 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    6 4 (by exact @boundg167) (by exact @boundg150) (by decide) (by decide)

theorem boundg164 : Universal (edge g164) 13 :=
  by_window ([g164p0, g164p1] : List (Rule (edge g164))).get 13 6 0 (by decide) (by decide)

theorem boundg163 : Universal (edge g163) 13 :=
  combine_pieces g163 g164 g147 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8]).get
    13 4 (by exact @boundg164) (by exact @boundg147) (by decide) (by decide)

def g162p6 : Rule (edge g162) :=
  labelled_rule g162 g18 g163 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg18) (by exact @boundg163) (by decide) (by decide)

theorem boundg162 : Universal (edge g162) 26 :=
  by_window ([g162p6] : List (Rule (edge g162))).get 26 0 13 (by decide) (by decide)

private def m125394025v13Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0, .inr (.inl 13)]).get
private theorem m125394025v13Outforward (t : ℕ) (h : 12≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125394025.tree) 13 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=13) (L:=edge g0) (F:=edge g162) ⟨m125394025v13Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg162) t R law
  rw [Fintype.card_fin]; omega

private theorem m125394025v13Outstrong (t : ℕ) (h : 12≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125394025.tree) 13 true t) (29+2*t) := by exact @m125394025v13Outforward t h
noncomputable def m125394025v13Out : MixedBranch.Entry where
  id := "c16-125394025"
  G := PortBatch.entry125394025.tree
  pivot := 13
  outgoing := true
  threshold := 12
  strong := fun t h => by exact @m125394025v13Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 13 true (by exact @PortBatch.case125394025) R law room
    · exact m125394025v13Outstrong t h R law (by omega)

def g168 : Edges 14 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,0), (9,10), (11,10), (12,11), (13,10)]

noncomputable def middle8grade : Fin 14 → ℕ := ([12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g168) 25 11 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g168) middle8grade 25 11 12 {0}
    [(1,0,false,0), (6,0,false,0), (9,0,false,0), (2,1,false,0), (7,6,true,0), (10,9,true,0), (3,2,false,0), (8,7,false,0), (11,10,false,0), (4,3,true,0), (5,3,true,0), (13,10,false,0), (12,11,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g168) (edge g0) middle8grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg0) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g169 : Edges 13 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (10,9), (11,10), (12,9)]

theorem boundg169 : Universal (edge g169) 13 :=
  combine_pieces g169 g164 g155 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3]).get
    13 4 (by exact @boundg164) (by exact @boundg155) (by decide) (by decide)

def g168p9 : Rule (edge g168) :=
  labelled_rule g168 g18 g169 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg18) (by exact @boundg169) (by decide) (by decide)

def g170 : Edges 13 := [(1,0), (2,1), (2,3), (2,4), (5,6), (7,6), (8,9), (10,9), (11,10), (12,9)]

theorem boundg170 : Universal (edge g170) 14 :=
  combine_pieces g170 g166 g158 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    7 9 (by exact @boundg166) (by exact @boundg158) (by decide) (by decide)

def g168p0 : Rule (edge g168) :=
  labelled_rule g168 g170 g18 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg170) (by exact @boundg18) (by decide) (by decide)

theorem boundg168 : Universal (edge g168) 25 :=
  ScoreSeed.by_scores ([g168p9, g168p0] : List (Rule (edge g168))).get 25 11 12 (by decide) middle8

private def m125394034v8Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m125394034v8Outforward (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125394034.tree) 8 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=8) (L:=edge g0) (F:=edge g168) ⟨m125394034v8Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg168) t R law
  rw [Fintype.card_fin]; omega

private theorem m125394034v8Outstrong (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125394034.tree) 8 true t) (29+2*t) := by exact @m125394034v8Outforward t h
noncomputable def m125394034v8Out : MixedBranch.Entry where
  id := "c16-125394034"
  G := PortBatch.entry125394034.tree
  pivot := 8
  outgoing := true
  threshold := 11
  strong := fun t h => by exact @m125394034v8Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 8 true (by exact @PortBatch.case125394034) R law room
    · exact m125394034v8Outstrong t h R law (by omega)

def g171 : Edges 14 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (11,12), (13,12)]

theorem boundg171 : Universal (edge g171) 25 :=
  LeafCertificates.relabel g171 g168 ([0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg168) (by decide)

private def m125394034v13Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0, .inr (.inl 13)]).get
private theorem m125394034v13Outforward (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125394034.tree) 13 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=13) (L:=edge g0) (F:=edge g171) ⟨m125394034v13Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg171) t R law
  rw [Fintype.card_fin]; omega

private theorem m125394034v13Outstrong (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125394034.tree) 13 true t) (29+2*t) := by exact @m125394034v13Outforward t h
noncomputable def m125394034v13Out : MixedBranch.Entry where
  id := "c16-125394034"
  G := PortBatch.entry125394034.tree
  pivot := 13
  outgoing := true
  threshold := 11
  strong := fun t h => by exact @m125394034v13Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 13 true (by exact @PortBatch.case125394034) R law room
    · exact m125394034v13Outstrong t h R law (by omega)

def g172 : Edges 13 := [(1,0), (2,1), (3,0), (3,4), (5,4), (5,6), (7,4), (8,0), (8,9), (10,9), (10,11), (12,9)]

def g173 : Edges 7 := [(1,0), (2,3), (4,3), (4,5), (6,3)]

theorem boundg173 : Universal (edge g173) 8 :=
  LeafCertificates.relabel g173 g141 ([6, 5, 3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @boundg141) (by decide)

noncomputable def a1roles : Fin 13 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 7 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g172) :=
  PortOrder.labelled g172 (PortOrder.four 0 4 7 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 11 8 0)
    (PortOrder.forests g18 g147 g173 g18) (PortOrder.four_bounds g18 g147 g173 g18 (by exact @boundg18) (by exact @boundg147) (by exact @boundg173) (by exact @boundg18))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g172.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g18 g147 g173 g18) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg172 : Universal (edge g172) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g172))).get ([a1] : List (PortOrder.Rule (edge g172))).get 24 12 (by decide) (by decide) (by decide)

private def m125394296v3Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
private theorem m125394296v3Outforward (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125394296.tree) 3 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=3) (L:=edge g30) (F:=edge g172) ⟨m125394296v3Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg30) (by exact @boundg172) t R law
  rw [Fintype.card_fin]; omega

private theorem m125394296v3Outstrong (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125394296.tree) 3 true t) (29+2*t) := by exact @m125394296v3Outforward t h
noncomputable def m125394296v3Out : MixedBranch.Entry where
  id := "c16-125394296"
  G := PortBatch.entry125394296.tree
  pivot := 3
  outgoing := true
  threshold := 11
  strong := fun t h => by exact @m125394296v3Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 3 true (by exact @PortBatch.case125394296) R law room
    · exact m125394296v3Outstrong t h R law (by omega)

def g174 : Edges 13 := [(1,0), (2,1), (3,0), (3,4), (5,4), (5,6), (7,4), (8,0), (8,9), (10,9), (11,10), (12,9)]

def g175 : Edges 13 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,7), (6,5), (9,8), (9,10), (9,12), (10,11)]

noncomputable def middle9grade : Fin 13 → ℕ := ([0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g175) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g175) middle9grade 22 10 11 {1}
    [(0,1,false,0), (3,0,true,0), (8,0,true,0), (4,3,false,0), (9,8,false,0), (5,4,true,0), (7,4,true,0), (10,9,true,0), (12,9,true,0), (6,5,false,0), (11,10,true,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g175) (edge g0) middle9grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg0) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g176 : Edges 12 := [(1,0), (2,3), (4,3), (4,5), (6,3), (7,8), (9,8), (10,9), (11,8)]

def g177 : Edges 5 := [(0,1), (2,1), (2,3), (4,1)]

def g178 : Edges 7 := [(1,0), (2,3), (4,3), (5,4), (6,3)]

theorem boundg177 : Universal (edge g177) 8 :=
  LeafCertificates.relabel g177 g157 ([3, 2, 1, 0, 4]).get false (by decide) (by decide) (by exact @boundg157) (by decide)

theorem boundg178 : Universal (edge g178) 7 :=
  LeafCertificates.relabel g178 PortPilot.g86 ([5, 6, 2, 1, 0, 4, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg86) (by decide)

theorem boundg176 : Universal (edge g176) 12 :=
  combine_pieces g176 g177 g178 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 7 (by exact @boundg177) (by exact @boundg178) (by decide) (by decide)

def g174p0 : Rule (edge g174) :=
  labelled_rule g174 g176 g18 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg176) (by exact @boundg18) (by decide) (by decide)

def g179 : Edges 12 := [(1,0), (2,1), (4,3), (4,5), (6,3), (7,0), (7,8), (9,8), (10,9), (11,8)]

def g180 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (5,4), (6,5), (7,4)]

def g181 : Edges 8 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,7), (5,6)]

noncomputable def middle10grade : Fin 8 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g181) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g181) middle10grade 12 5 6 {1}
    [(0,1,false,0), (3,0,true,0), (4,3,false,0), (5,4,true,0), (7,4,true,0), (6,5,true,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g181) (edge g0) middle10grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg0) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g180p0 : Rule (edge g180) :=
  labelled_rule g180 g178 g18 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg178) (by exact @boundg18) (by decide) (by decide)

def g182 : Edges 7 := [(1,0), (2,1), (4,3), (5,4), (6,3)]

def g183 : Edges 3 := [(1,0), (2,1)]

theorem boundg183 : Universal (edge g183) 3 :=
  LeafCertificates.relabel g183 PortPilot.g22 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

theorem boundg182 : Universal (edge g182) 7 :=
  combine_pieces g182 g183 g155 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3]).get
    3 4 (by exact @boundg183) (by exact @boundg155) (by decide) (by decide)

def g180p3 : Rule (edge g180) :=
  labelled_rule g180 g18 g182 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg18) (by exact @boundg182) (by decide) (by decide)

theorem boundg180 : Universal (edge g180) 12 :=
  ScoreSeed.by_scores ([g180p0, g180p3] : List (Rule (edge g180))).get 12 5 6 (by decide) (PortOrder.turn_middle (D:=edge g180) (E:=edge g181) (by decide) middle10 (by decide))

theorem boundg179 : Universal (edge g179) 12 :=
  combine_pieces g179 g180 g147 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @boundg180) (by exact @boundg147) (by decide) (by decide)

def g174p3 : Rule (edge g174) :=
  labelled_rule g174 g18 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg18) (by exact @boundg179) (by decide) (by decide)

theorem boundg174 : Universal (edge g174) 22 :=
  ScoreSeed.by_scores ([g174p0, g174p3] : List (Rule (edge g174))).get 22 10 11 (by decide) (PortOrder.turn_middle (D:=edge g174) (E:=edge g175) (by decide) middle9 (by decide))

private def m125394297v3Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
private theorem m125394297v3Outforward (t : ℕ) (h : 9≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125394297.tree) 3 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=3) (L:=edge g30) (F:=edge g174) ⟨m125394297v3Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg30) (by exact @boundg174) t R law
  rw [Fintype.card_fin]; omega

private theorem m125394297v3Outstrong (t : ℕ) (h : 9≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125394297.tree) 3 true t) (29+2*t) := by exact @m125394297v3Outforward t h
noncomputable def m125394297v3Out : MixedBranch.Entry where
  id := "c16-125394297"
  G := PortBatch.entry125394297.tree
  pivot := 3
  outgoing := true
  threshold := 9
  strong := fun t h => by exact @m125394297v3Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 3 true (by exact @PortBatch.case125394297) R law room
    · exact m125394297v3Outstrong t h R law (by omega)

def g184 : Edges 14 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12)]

def g185 : Edges 14 := [(0,1), (0,6), (0,11), (1,2), (2,3), (3,4), (3,5), (7,6), (7,8), (7,10), (9,8), (12,11), (12,13)]

noncomputable def middle11grade : Fin 14 → ℕ := ([0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g185) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g185) middle11grade 24 11 13 {3}
    [(2,3,false,0), (1,2,false,0), (0,1,false,0), (6,0,true,0), (11,0,true,0), (7,6,false,0), (12,11,false,0), (8,7,true,0), (10,7,true,0), (9,8,false,0), (13,12,true,0), (4,3,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g185) (edge g0) middle11grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg0) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g186 : Edges 13 := [(1,0), (2,1), (3,2), (4,3), (5,3), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11)]

def g187 : Edges 9 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (6,7), (8,7)]

def g188 : Edges 8 := [(1,0), (2,1), (3,2), (4,3), (5,3), (7,6)]

def g189 : Edges 6 := [(1,0), (2,1), (3,2), (4,3), (5,3)]

theorem boundg189 : Universal (edge g189) 7 :=
  LeafCertificates.relabel g189 PortBatch.g584 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

theorem boundg188 : Universal (edge g188) 8 :=
  combine_pieces g188 g189 g143 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    7 2 (by exact @boundg189) (by exact @boundg143) (by decide) (by decide)

def g187p6 : Rule (edge g187) :=
  labelled_rule g187 g18 g188 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg18) (by exact @boundg188) (by decide) (by decide)

def g190 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg190 : Universal (edge g190) 5 :=
  LeafCertificates.relabel g190 g113 ([2, 0, 1, 3]).get true (by decide) (by decide) (by exact @boundg113) (by decide)

def g187p1 : Rule (edge g187) :=
  labelled_rule g187 g190 g150 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    5 4 (by exact @boundg190) (by exact @boundg150) (by decide) (by decide)

theorem boundg187 : Universal (edge g187) 13 :=
  by_window ([g187p6, g187p1] : List (Rule (edge g187))).get 13 0 4 (by decide) (by decide)

theorem boundg186 : Universal (edge g186) 13 :=
  combine_pieces g186 g187 g147 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8]).get
    13 4 (by exact @boundg187) (by exact @boundg147) (by decide) (by decide)

def g184p6 : Rule (edge g184) :=
  labelled_rule g184 g18 g186 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg18) (by exact @boundg186) (by decide) (by decide)

def g191 : Edges 13 := [(1,0), (2,1), (3,2), (4,2), (5,6), (7,6), (7,8), (9,6), (10,11), (12,11)]

def g192 : Edges 8 := [(1,0), (2,1), (3,2), (4,2), (5,6), (7,6)]

def g193 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg193 : Universal (edge g193) 6 :=
  LeafCertificates.relabel g193 g88 ([2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @boundg88) (by decide)

theorem boundg192 : Universal (edge g192) 9 :=
  combine_pieces g192 g193 g160 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    6 4 (by exact @boundg193) (by exact @boundg160) (by decide) (by decide)

theorem boundg191 : Universal (edge g191) 14 :=
  combine_pieces g191 g177 g192 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7]).get
    8 9 (by exact @boundg177) (by exact @boundg192) (by decide) (by decide)

def g184p0 : Rule (edge g184) :=
  labelled_rule g184 g191 g18 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg191) (by exact @boundg18) (by decide) (by decide)

theorem boundg184 : Universal (edge g184) 24 :=
  ScoreSeed.by_scores ([g184p6, g184p0] : List (Rule (edge g184))).get 24 10 12 (by decide) (PortOrder.turn_middle (D:=edge g184) (E:=edge g185) (by decide) middle11 (by decide))

private def m125394297v13Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0, .inr (.inl 13)]).get
private theorem m125394297v13Outforward (t : ℕ) (h : 10≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125394297.tree) 13 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=13) (L:=edge g0) (F:=edge g184) ⟨m125394297v13Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg184) t R law
  rw [Fintype.card_fin]; omega

private theorem m125394297v13Outstrong (t : ℕ) (h : 10≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125394297.tree) 13 true t) (29+2*t) := by exact @m125394297v13Outforward t h
noncomputable def m125394297v13Out : MixedBranch.Entry where
  id := "c16-125394297"
  G := PortBatch.entry125394297.tree
  pivot := 13
  outgoing := true
  threshold := 10
  strong := fun t h => by exact @m125394297v13Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 13 true (by exact @PortBatch.case125394297) R law room
    · exact m125394297v13Outstrong t h R law (by omega)

def g194 : Edges 13 := [(1,0), (2,1), (3,0), (3,4), (5,4), (6,5), (7,4), (8,0), (8,9), (10,9), (11,10), (12,9)]

def g195 : Edges 13 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,7), (5,6), (9,8), (9,10), (9,12), (10,11)]

noncomputable def middle12grade : Fin 13 → ℕ := ([0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g195) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g195) middle12grade 22 10 11 {1}
    [(0,1,false,0), (3,0,true,0), (8,0,true,0), (4,3,false,0), (9,8,false,0), (5,4,true,0), (7,4,true,0), (10,9,true,0), (12,9,true,0), (6,5,true,0), (11,10,true,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g195) (edge g0) middle12grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg0) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g196 : Edges 12 := [(1,0), (2,3), (4,3), (5,4), (6,3), (7,8), (9,8), (10,9), (11,8)]

theorem boundg196 : Universal (edge g196) 12 :=
  combine_pieces g196 g159 g178 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    7 7 (by exact @boundg159) (by exact @boundg178) (by decide) (by decide)

def g194p0 : Rule (edge g194) :=
  labelled_rule g194 g196 g18 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg196) (by exact @boundg18) (by decide) (by decide)

def g197 : Edges 12 := [(1,0), (2,1), (4,3), (5,4), (6,3), (7,0), (7,8), (9,8), (10,9), (11,8)]

theorem boundg197 : Universal (edge g197) 12 :=
  combine_pieces g197 g180 g155 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @boundg180) (by exact @boundg155) (by decide) (by decide)

def g194p3 : Rule (edge g194) :=
  labelled_rule g194 g18 g197 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg18) (by exact @boundg197) (by decide) (by decide)

theorem boundg194 : Universal (edge g194) 22 :=
  ScoreSeed.by_scores ([g194p0, g194p3] : List (Rule (edge g194))).get 22 10 11 (by decide) (PortOrder.turn_middle (D:=edge g194) (E:=edge g195) (by decide) middle12 (by decide))

private def m125394306v3Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
private theorem m125394306v3Outforward (t : ℕ) (h : 9≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125394306.tree) 3 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=3) (L:=edge g30) (F:=edge g194) ⟨m125394306v3Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg30) (by exact @boundg194) t R law
  rw [Fintype.card_fin]; omega

private theorem m125394306v3Outstrong (t : ℕ) (h : 9≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125394306.tree) 3 true t) (29+2*t) := by exact @m125394306v3Outforward t h
noncomputable def m125394306v3Out : MixedBranch.Entry where
  id := "c16-125394306"
  G := PortBatch.entry125394306.tree
  pivot := 3
  outgoing := true
  threshold := 9
  strong := fun t h => by exact @m125394306v3Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 3 true (by exact @PortBatch.case125394306) R law room
    · exact m125394306v3Outstrong t h R law (by omega)

def g198 : Edges 14 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (6,7), (8,7), (9,0), (9,10), (11,10), (12,11), (13,10)]

def g199 : Edges 14 := [(0,1), (0,6), (0,9), (1,2), (2,3), (3,4), (3,5), (7,6), (7,8), (10,9), (10,11), (10,13), (11,12)]

noncomputable def middle13grade : Fin 14 → ℕ := ([0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g199) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g199) middle13grade 24 11 13 {3}
    [(2,3,false,0), (4,3,true,0), (1,2,false,0), (0,1,false,0), (6,0,true,0), (9,0,true,0), (7,6,false,0), (10,9,false,0), (8,7,true,0), (11,10,true,0), (13,10,true,0), (12,11,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g199) (edge g0) middle13grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg0) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g200 : Edges 13 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (6,7), (8,7), (10,9), (11,10), (12,9)]

theorem boundg200 : Universal (edge g200) 13 :=
  combine_pieces g200 g187 g155 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3]).get
    13 4 (by exact @boundg187) (by exact @boundg155) (by decide) (by decide)

def g198p9 : Rule (edge g198) :=
  labelled_rule g198 g18 g200 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg18) (by exact @boundg200) (by decide) (by decide)

def g201 : Edges 13 := [(1,0), (2,1), (3,2), (4,2), (5,6), (7,6), (8,9), (10,9), (11,10), (12,9)]

theorem boundg201 : Universal (edge g201) 14 :=
  combine_pieces g201 g159 g192 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 9 (by exact @boundg159) (by exact @boundg192) (by decide) (by decide)

def g198p0 : Rule (edge g198) :=
  labelled_rule g198 g201 g18 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg201) (by exact @boundg18) (by decide) (by decide)

theorem boundg198 : Universal (edge g198) 24 :=
  ScoreSeed.by_scores ([g198p9, g198p0] : List (Rule (edge g198))).get 24 10 12 (by decide) (PortOrder.turn_middle (D:=edge g198) (E:=edge g199) (by decide) middle13 (by decide))

private def m125394306v8Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m125394306v8Outforward (t : ℕ) (h : 10≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125394306.tree) 8 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=8) (L:=edge g0) (F:=edge g198) ⟨m125394306v8Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg198) t R law
  rw [Fintype.card_fin]; omega

private theorem m125394306v8Outstrong (t : ℕ) (h : 10≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125394306.tree) 8 true t) (29+2*t) := by exact @m125394306v8Outforward t h
noncomputable def m125394306v8Out : MixedBranch.Entry where
  id := "c16-125394306"
  G := PortBatch.entry125394306.tree
  pivot := 8
  outgoing := true
  threshold := 10
  strong := fun t h => by exact @m125394306v8Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 8 true (by exact @PortBatch.case125394306) R law room
    · exact m125394306v8Outstrong t h R law (by omega)

def g202 : Edges 14 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (11,12), (13,12)]

theorem boundg202 : Universal (edge g202) 24 :=
  LeafCertificates.relabel g202 g198 ([0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg198) (by decide)

private def m125394306v13Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0, .inr (.inl 13)]).get
private theorem m125394306v13Outforward (t : ℕ) (h : 10≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125394306.tree) 13 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=13) (L:=edge g0) (F:=edge g202) ⟨m125394306v13Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg202) t R law
  rw [Fintype.card_fin]; omega

private theorem m125394306v13Outstrong (t : ℕ) (h : 10≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125394306.tree) 13 true t) (29+2*t) := by exact @m125394306v13Outforward t h
noncomputable def m125394306v13Out : MixedBranch.Entry where
  id := "c16-125394306"
  G := PortBatch.entry125394306.tree
  pivot := 13
  outgoing := true
  threshold := 10
  strong := fun t h => by exact @m125394306v13Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 13 true (by exact @PortBatch.case125394306) R law room
    · exact m125394306v13Outstrong t h R law (by omega)

def g203 : Edges 4 := [(0,1), (0,3), (2,1)]

def g204 : Edges 11 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (6,10), (8,7), (9,7)]

theorem boundg203 : Universal (edge g203) 4 :=
  LeafCertificates.relabel g203 g147 ([1, 0, 3, 2]).get false (by decide) (by decide) (by exact @boundg147) (by decide)

def g205 : Edges 10 := [(1,0), (1,2), (3,2), (3,4), (3,5), (7,6), (8,6)]

def g206 : Edges 6 := [(1,0), (1,2), (3,2), (3,4), (3,5)]

def g207 : Edges 5 := [(1,0), (1,2)]

def g208 : Edges 3 := [(1,0), (1,2)]

theorem boundg208 : Universal (edge g208) 4 :=
  LeafCertificates.relabel g208 g160 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg160) (by decide)

theorem boundg207 : Universal (edge g207) 5 :=
  combine_pieces g207 g208 g30 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1]).get
    4 2 (by exact @boundg208) (by exact @boundg30) (by decide) (by decide)

def g206p3 : Rule (edge g206) :=
  labelled_rule g206 g18 g207 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg18) (by exact @boundg207) (by decide) (by decide)

theorem boundg206 : Universal (edge g206) 10 :=
  by_window ([g206p3] : List (Rule (edge g206))).get 10 0 5 (by decide) (by decide)

theorem boundg205 : Universal (edge g205) 10 :=
  combine_pieces g205 g206 g140 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @boundg206) (by exact @boundg140) (by decide) (by decide)

def g204p6 : Rule (edge g204) :=
  labelled_rule g204 g18 g205 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg18) (by exact @boundg205) (by decide) (by decide)

theorem boundg204 : Universal (edge g204) 20 :=
  by_window ([g204p6] : List (Rule (edge g204))).get 20 0 10 (by decide) (by decide)

private def m125432669v6Outmap : Fin 16 → Fin 4 ⊕ (Fin 11 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
private theorem m125432669v6Outforward (t : ℕ) (h : 9≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125432669.tree) 6 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=6) (L:=edge g203) (F:=edge g204) ⟨m125432669v6Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg203) (by exact @boundg204) t R law
  rw [Fintype.card_fin]; omega

private theorem m125432669v6Outstrong (t : ℕ) (h : 9≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry125432669.tree) 6 true t) (29+2*t) := by exact @m125432669v6Outforward t h
noncomputable def m125432669v6Out : MixedBranch.Entry where
  id := "c16-125432669"
  G := PortBatch.entry125432669.tree
  pivot := 6
  outgoing := true
  threshold := 9
  strong := fun t h => by exact @m125432669v6Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 6 true (by exact @PortBatch.case125432669) R law room
    · exact m125432669v6Outstrong t h R law (by omega)

def g209 : Edges 4 := [(0,1), (2,1), (2,3)]

theorem boundg209 : Universal (edge g209) 4 :=
  LeafCertificates.relabel g209 g203 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @boundg203) (by decide)

private def m206679362v0Outmap : Fin 16 → Fin 4 ⊕ (Fin 11 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
private theorem m206679362v0Outforward (t : ℕ) (h : 9≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry206679362.tree) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g209) (F:=edge g204) ⟨m206679362v0Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg209) (by exact @boundg204) t R law
  rw [Fintype.card_fin]; omega

private theorem m206679362v0Outstrong (t : ℕ) (h : 9≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry206679362.tree) 0 true t) (29+2*t) := by exact @m206679362v0Outforward t h
noncomputable def m206679362v0Out : MixedBranch.Entry where
  id := "c16-206679362"
  G := PortBatch.entry206679362.tree
  pivot := 0
  outgoing := true
  threshold := 9
  strong := fun t h => by exact @m206679362v0Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case206679362) R law room
    · exact m206679362v0Outstrong t h R law (by omega)

def g210 : Edges 12 := [(0,1), (0,8), (2,1), (3,1), (3,4), (3,7), (5,4), (6,4), (9,8), (9,10), (9,11)]

def g211 : Edges 6 := [(0,2), (3,2), (3,4), (3,5)]

theorem boundg211 : Universal (edge g211) 8 :=
  combine_pieces g211 g142 g0 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 1 (by exact @boundg142) (by exact @boundg0) (by decide) (by decide)

noncomputable def a2roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 6 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 6)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 6)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 6)⟩, .inr ⟨(true,false),(3 : Fin 6)⟩, .inr ⟨(true,false),(4 : Fin 6)⟩, .inr ⟨(true,false),(5 : Fin 6)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g210) :=
  PortOrder.labelled g210 (PortOrder.four 0 4 6 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests g18 g140 g211 g18) (PortOrder.four_bounds g18 g140 g211 g18 (by exact @boundg18) (by exact @boundg140) (by exact @boundg211) (by exact @boundg18))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g210.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g18 g140 g211 g18) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg210 : Universal (edge g210) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g210))).get ([a2] : List (PortOrder.Rule (edge g210))).get 22 11 (by decide) (by decide) (by decide)

def g212 : Edges 16 := [(0,1), (0,12), (2,1), (3,2), (4,3), (5,3), (6,3), (7,1), (7,8), (7,11), (9,8), (10,8), (13,12), (13,14), (13,15)]

private def m214468140v3Inmap : Fin 16 → Fin 3 ⊕ (Fin 12 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
private theorem m214468140v3Inforward (t : ℕ) (h : 10≤t) : Universal (LeafTransfer.Add (edge g212) 3 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=3) (L:=edge g13) (F:=edge g210) ⟨m214468140v3Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg13) (by exact @boundg210) t R law
  rw [Fintype.card_fin]; omega

private theorem m214468140v3Instrong (t : ℕ) (h : 10≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry214468140.tree) 3 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry214468140.tree) (edge g212) 3 t (29+2*t) (by decide) (by exact @m214468140v3Inforward t h)
noncomputable def m214468140v3In : MixedBranch.Entry where
  id := "c16-214468140"
  G := PortBatch.entry214468140.tree
  pivot := 3
  outgoing := false
  threshold := 10
  strong := fun t h => by exact @m214468140v3Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 3 false (by exact @PortBatch.case214468140) R law room
    · exact m214468140v3Instrong t h R law (by omega)

def g213 : Edges 2 := [(0,1)]

def g214 : Edges 13 := [(0,1), (0,7), (0,12), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (8,9), (8,10), (8,11)]

theorem boundg213 : Universal (edge g213) 2 :=
  LeafCertificates.relabel g213 g143 ([1, 0]).get false (by decide) (by decide) (by exact @boundg143) (by decide)

noncomputable def middle14grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g214) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g214) middle14grade 24 10 13 {8}
    [(7,8,true,0), (9,8,true,0), (0,7,false,0), (1,0,true,0), (12,0,true,0), (2,1,false,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g214) (edge g0) middle14grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg0) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g215 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10)]

def g216 : Edges 6 := [(1,0), (1,2), (3,2), (4,2), (5,2)]

def g217 : Edges 6 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg216 : Universal (edge g216) 10 :=
  LeafCertificates.relabel g216 PortBatch.g546 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg546) (by decide)

theorem boundg217 : Universal (edge g217) 8 :=
  LeafCertificates.relabel g217 PortBatch.g618 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg618) (by decide)

theorem boundg215 : Universal (edge g215) 14 :=
  combine_pieces g215 g216 g217 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 8 (by exact @boundg216) (by exact @boundg217) (by decide) (by decide)

def g214p0 : Rule (edge g214) :=
  labelled_rule g214 g18 g215 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg18) (by exact @boundg215) (by decide) (by decide)

def g218 : Edges 12 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,8), (7,9), (7,10)]

theorem boundg218 : Universal (edge g218) 14 :=
  LeafCertificates.relabel g218 PortBatch.g677 ([1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 0]).get true (by decide) (by decide) (by exact @PortBatch.boundg677) (by decide)

def g214p7 : Rule (edge g214) :=
  labelled_rule g214 g218 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg218) (by exact @boundg18) (by decide) (by decide)

theorem boundg214 : Universal (edge g214) 24 :=
  ScoreSeed.by_scores ([g214p0, g214p7] : List (Rule (edge g214))).get 24 10 13 (by decide) middle14

private def m215010824v7Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
private theorem m215010824v7Outforward (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry215010824.tree) 7 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=7) (L:=edge g213) (F:=edge g214) ⟨m215010824v7Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg213) (by exact @boundg214) t R law
  rw [Fintype.card_fin]; omega

private theorem m215010824v7Outstrong (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry215010824.tree) 7 true t) (29+2*t) := by exact @m215010824v7Outforward t h
noncomputable def m215010824v7Out : MixedBranch.Entry where
  id := "c16-215010824"
  G := PortBatch.entry215010824.tree
  pivot := 7
  outgoing := true
  threshold := 11
  strong := fun t h => by exact @m215010824v7Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 7 true (by exact @PortBatch.case215010824) R law room
    · exact m215010824v7Outstrong t h R law (by omega)

def g219 : Edges 14 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13)]

theorem boundg219 : Universal (edge g219) 17 :=
  LeafCertificates.relabel g219 PortBatch.g624 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg624) (by decide)

private def m215011848v0Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
private theorem m215011848v0Outforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry215011848.tree) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g0) (F:=edge g219) ⟨m215011848v0Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg219) t R law
  rw [Fintype.card_fin]; omega

private theorem m215011848v0Outstrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry215011848.tree) 0 true t) (29+2*t) := by exact @m215011848v0Outforward t h
noncomputable def m215011848v0Out : MixedBranch.Entry where
  id := "c16-215011848"
  G := PortBatch.entry215011848.tree
  pivot := 0
  outgoing := true
  threshold := 3
  strong := fun t h => by exact @m215011848v0Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case215011848) R law room
    · exact m215011848v0Outstrong t h R law (by omega)

def g220 : Edges 13 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (8,9), (8,10), (8,11), (12,0)]

noncomputable def middle15grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g220) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g220) middle15grade 24 10 13 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (0,7,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (11,8,true,0), (12,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g220) (edge g0) middle15grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg0) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g221 : Edges 12 := [(0,1), (0,6), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,0)]

def g222 : Edges 8 := [(0,1), (0,2), (3,2), (3,4), (3,5), (3,6), (7,0)]

def g223 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg222 : Universal (edge g222) 12 :=
  LeafCertificates.relabel g222 PortBatch.g364 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg364) (by decide)

theorem boundg223 : Universal (edge g223) 6 :=
  LeafCertificates.relabel g223 g167 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg167) (by decide)

theorem boundg221 : Universal (edge g221) 14 :=
  combine_pieces g221 g222 g223 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 6 (by exact @boundg222) (by exact @boundg223) (by decide) (by decide)

def g220p2 : Rule (edge g220) :=
  labelled_rule g220 g18 g221 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg18) (by exact @boundg221) (by decide) (by decide)

def g224 : Edges 12 := [(0,1), (0,6), (2,1), (7,6), (7,8), (7,9), (7,10), (11,0)]

def g225 : Edges 9 := [(0,1), (0,3), (2,1), (4,3), (4,5), (4,6), (4,7), (8,0)]

theorem boundg225 : Universal (edge g225) 14 :=
  LeafCertificates.relabel g225 PortBatch.g629 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg629) (by decide)

theorem boundg224 : Universal (edge g224) 14 :=
  combine_pieces g224 g225 g13 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 3 (by exact @boundg225) (by exact @boundg13) (by decide) (by decide)

def g220p3 : Rule (edge g220) :=
  labelled_rule g220 g224 g18 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg224) (by exact @boundg18) (by decide) (by decide)

theorem boundg220 : Universal (edge g220) 24 :=
  ScoreSeed.by_scores ([g220p2, g220p3] : List (Rule (edge g220))).get 24 10 13 (by decide) middle15

private def m215011848v7Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
private theorem m215011848v7Outforward (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry215011848.tree) 7 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=7) (L:=edge g213) (F:=edge g220) ⟨m215011848v7Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg213) (by exact @boundg220) t R law
  rw [Fintype.card_fin]; omega

private theorem m215011848v7Outstrong (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry215011848.tree) 7 true t) (29+2*t) := by exact @m215011848v7Outforward t h
noncomputable def m215011848v7Out : MixedBranch.Entry where
  id := "c16-215011848"
  G := PortBatch.entry215011848.tree
  pivot := 7
  outgoing := true
  threshold := 11
  strong := fun t h => by exact @m215011848v7Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 7 true (by exact @PortBatch.case215011848) R law room
    · exact m215011848v7Outstrong t h R law (by omega)

def g226 : Edges 13 := [(1,0), (1,2), (1,6), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (9,10), (9,11), (9,12)]

def g227 : Edges 8 := [(2,1), (3,1), (4,0), (4,5), (4,6), (4,7)]

theorem boundg227 : Universal (edge g227) 9 :=
  LeafCertificates.relabel g227 PortBatch.g614 ([0, 6, 5, 7, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg614) (by decide)

noncomputable def a3roles : Fin 13 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 8 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 8)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g226) :=
  PortOrder.labelled g226 (PortOrder.four 0 8 3 0) (PortOrder.four 0 9 3 0) (PortOrder.four 0 9 11 0)
    (PortOrder.forests g18 g227 g13 g18) (PortOrder.four_bounds g18 g227 g13 g18 (by exact @boundg18) (by exact @boundg227) (by exact @boundg13) (by exact @boundg18))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g226.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g18 g227 g13 g18) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg226 : Universal (edge g226) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g226))).get ([a3] : List (PortOrder.Rule (edge g226))).get 24 12 (by decide) (by decide) (by decide)

private def m224681313v9Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
private theorem m224681313v9Outforward (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry224681313.tree) 9 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=9) (L:=edge g213) (F:=edge g226) ⟨m224681313v9Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg213) (by exact @boundg226) t R law
  rw [Fintype.card_fin]; omega

private theorem m224681313v9Outstrong (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry224681313.tree) 9 true t) (29+2*t) := by exact @m224681313v9Outforward t h
noncomputable def m224681313v9Out : MixedBranch.Entry where
  id := "c16-224681313"
  G := PortBatch.entry224681313.tree
  pivot := 9
  outgoing := true
  threshold := 11
  strong := fun t h => by exact @m224681313v9Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 9 true (by exact @PortBatch.case224681313) R law room
    · exact m224681313v9Outstrong t h R law (by omega)

def g228 : Edges 14 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,6), (10,9), (10,11), (10,12), (10,13)]

theorem boundg228 : Universal (edge g228) 17 :=
  LeafCertificates.relabel g228 PortBatch.g706 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg706) (by decide)

private def m314892748v0Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
private theorem m314892748v0Outforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry314892748.tree) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g0) (F:=edge g228) ⟨m314892748v0Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg228) t R law
  rw [Fintype.card_fin]; omega

private theorem m314892748v0Outstrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry314892748.tree) 0 true t) (29+2*t) := by exact @m314892748v0Outforward t h
noncomputable def m314892748v0Out : MixedBranch.Entry where
  id := "c16-314892748"
  G := PortBatch.entry314892748.tree
  pivot := 0
  outgoing := true
  threshold := 3
  strong := fun t h => by exact @m314892748v0Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case314892748) R law room
    · exact m314892748v0Outstrong t h R law (by omega)

private def m314892748v7Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
private theorem m314892748v7Outforward (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry314892748.tree) 7 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=7) (L:=edge g30) (F:=edge g220) ⟨m314892748v7Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg30) (by exact @boundg220) t R law
  rw [Fintype.card_fin]; omega

private theorem m314892748v7Outstrong (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry314892748.tree) 7 true t) (29+2*t) := by exact @m314892748v7Outforward t h
noncomputable def m314892748v7Out : MixedBranch.Entry where
  id := "c16-314892748"
  G := PortBatch.entry314892748.tree
  pivot := 7
  outgoing := true
  threshold := 11
  strong := fun t h => by exact @m314892748v7Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 7 true (by exact @PortBatch.case314892748) R law room
    · exact m314892748v7Outstrong t h R law (by omega)

def g229 : Edges 13 := [(1,0), (1,2), (1,6), (2,3), (4,3), (5,3), (7,6), (8,6), (9,0), (9,10), (9,11), (9,12)]

def g230 : Edges 9 := [(1,2), (3,2), (4,2), (5,0), (5,6), (5,7), (5,8)]

def g231 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg231 : Universal (edge g231) 8 :=
  LeafCertificates.relabel g231 g16 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg16) (by decide)

theorem boundg230 : Universal (edge g230) 11 :=
  combine_pieces g230 g231 g152 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @boundg231) (by exact @boundg152) (by decide) (by decide)

noncomputable def a4roles : Fin 13 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 9 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 9)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 9)⟩, .inr ⟨(false,true),(2 : Fin 9)⟩, .inr ⟨(false,true),(3 : Fin 9)⟩, .inr ⟨(false,true),(4 : Fin 9)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(5 : Fin 9)⟩, .inr ⟨(false,true),(6 : Fin 9)⟩, .inr ⟨(false,true),(7 : Fin 9)⟩, .inr ⟨(false,true),(8 : Fin 9)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g229) :=
  PortOrder.labelled g229 (PortOrder.four 0 9 2 0) (PortOrder.four 0 11 2 0) (PortOrder.four 0 11 11 0)
    (PortOrder.forests g18 g230 g30 g18) (PortOrder.four_bounds g18 g230 g30 g18 (by exact @boundg18) (by exact @boundg230) (by exact @boundg30) (by exact @boundg18))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g229.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g18 g230 g30 g18) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg229 : Universal (edge g229) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g229))).get ([a4] : List (PortOrder.Rule (edge g229))).get 24 12 (by decide) (by decide) (by decide)

private def m320113268v9Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
private theorem m320113268v9Outforward (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry320113268.tree) 9 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=9) (L:=edge g213) (F:=edge g229) ⟨m320113268v9Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg213) (by exact @boundg229) t R law
  rw [Fintype.card_fin]; omega

private theorem m320113268v9Outstrong (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry320113268.tree) 9 true t) (29+2*t) := by exact @m320113268v9Outforward t h
noncomputable def m320113268v9Out : MixedBranch.Entry where
  id := "c16-320113268"
  G := PortBatch.entry320113268.tree
  pivot := 9
  outgoing := true
  threshold := 11
  strong := fun t h => by exact @m320113268v9Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 9 true (by exact @PortBatch.case320113268) R law room
    · exact m320113268v9Outstrong t h R law (by omega)

def g232 : Edges 13 := [(1,0), (1,2), (1,6), (3,2), (3,4), (3,5), (7,6), (8,6), (9,0), (9,10), (9,11), (9,12)]

def g233 : Edges 9 := [(2,1), (2,3), (2,4), (5,0), (5,6), (5,7), (5,8)]

theorem boundg233 : Universal (edge g233) 11 :=
  combine_pieces g233 g231 g167 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @boundg231) (by exact @boundg167) (by decide) (by decide)

noncomputable def a5roles : Fin 13 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 9 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 9)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 9)⟩, .inr ⟨(false,true),(2 : Fin 9)⟩, .inr ⟨(false,true),(3 : Fin 9)⟩, .inr ⟨(false,true),(4 : Fin 9)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(5 : Fin 9)⟩, .inr ⟨(false,true),(6 : Fin 9)⟩, .inr ⟨(false,true),(7 : Fin 9)⟩, .inr ⟨(false,true),(8 : Fin 9)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g232) :=
  PortOrder.labelled g232 (PortOrder.four 0 9 2 0) (PortOrder.four 0 11 2 0) (PortOrder.four 0 11 11 0)
    (PortOrder.forests g18 g233 g30 g18) (PortOrder.four_bounds g18 g233 g30 g18 (by exact @boundg18) (by exact @boundg233) (by exact @boundg30) (by exact @boundg18))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g232.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g18 g233 g30 g18) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg232 : Universal (edge g232) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g232))).get ([a5] : List (PortOrder.Rule (edge g232))).get 24 12 (by decide) (by decide) (by decide)

private def m320113308v9Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
private theorem m320113308v9Outforward (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry320113308.tree) 9 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=9) (L:=edge g213) (F:=edge g232) ⟨m320113308v9Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg213) (by exact @boundg232) t R law
  rw [Fintype.card_fin]; omega

private theorem m320113308v9Outstrong (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry320113308.tree) 9 true t) (29+2*t) := by exact @m320113308v9Outforward t h
noncomputable def m320113308v9Out : MixedBranch.Entry where
  id := "c16-320113308"
  G := PortBatch.entry320113308.tree
  pivot := 9
  outgoing := true
  threshold := 11
  strong := fun t h => by exact @m320113308v9Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 9 true (by exact @PortBatch.case320113308) R law room
    · exact m320113308v9Outstrong t h R law (by omega)

def g234 : Edges 11 := [(1,0), (2,1), (3,2), (4,1), (5,1), (6,0), (7,6), (8,7), (9,6), (10,6)]

theorem boundg234 : Universal (edge g234) 16 :=
  LeafCertificates.relabel g234 PortBatch.g772 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg772) (by decide)

private def m324186650v0Outmap : Fin 16 → Fin 4 ⊕ (Fin 11 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
private theorem m324186650v0Outforward (t : ℕ) (h : 5≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry324186650.tree) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g209) (F:=edge g234) ⟨m324186650v0Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg209) (by exact @boundg234) t R law
  rw [Fintype.card_fin]; omega

private theorem m324186650v0Outstrong (t : ℕ) (h : 5≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry324186650.tree) 0 true t) (29+2*t) := by exact @m324186650v0Outforward t h
noncomputable def m324186650v0Out : MixedBranch.Entry where
  id := "c16-324186650"
  G := PortBatch.entry324186650.tree
  pivot := 0
  outgoing := true
  threshold := 5
  strong := fun t h => by exact @m324186650v0Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case324186650) R law room
    · exact m324186650v0Outstrong t h R law (by omega)

def g235 : Edges 4 := [(1,0)]

def g236 : Edges 11 := [(0,1), (2,1), (3,2), (4,3), (5,2), (6,2), (7,0), (7,8), (9,8), (9,10)]

theorem boundg235 : Universal (edge g235) 4 :=
  LeafCertificates.relabel g235 PortPilot.g63 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg63) (by decide)

def g237 : Edges 10 := [(0,1), (2,1), (3,2), (4,3), (5,2), (6,2), (8,7), (8,9)]

def g238 : Edges 7 := [(0,1), (2,1), (3,2), (4,3), (5,2), (6,2)]

theorem boundg238 : Universal (edge g238) 9 :=
  LeafCertificates.relabel g238 PortBatch.g759 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg759) (by decide)

theorem boundg237 : Universal (edge g237) 11 :=
  combine_pieces g237 g238 g208 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    9 4 (by exact @boundg238) (by exact @boundg208) (by decide) (by decide)

def g236p7 : Rule (edge g236) :=
  labelled_rule g236 g18 g237 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg18) (by exact @boundg237) (by decide) (by decide)

def g239 : Edges 6 := [(1,0), (2,1), (3,2), (4,1), (5,1)]

theorem boundg239 : Universal (edge g239) 8 :=
  LeafCertificates.relabel g239 g111 ([4, 0, 1, 2, 3, 5]).get true (by decide) (by decide) (by exact @boundg111) (by decide)

def g236p0 : Rule (edge g236) :=
  labelled_rule g236 g209 g239 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @boundg209) (by exact @boundg239) (by decide) (by decide)

theorem boundg236 : Universal (edge g236) 16 :=
  by_window ([g236p7, g236p0] : List (Rule (edge g236))).get 16 0 8 (by decide) (by decide)

private def m324186650v2Outmap : Fin 16 → Fin 4 ⊕ (Fin 11 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
private theorem m324186650v2Outforward (t : ℕ) (h : 5≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry324186650.tree) 2 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=2) (L:=edge g235) (F:=edge g236) ⟨m324186650v2Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg235) (by exact @boundg236) t R law
  rw [Fintype.card_fin]; omega

private theorem m324186650v2Outstrong (t : ℕ) (h : 5≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry324186650.tree) 2 true t) (29+2*t) := by exact @m324186650v2Outforward t h
noncomputable def m324186650v2Out : MixedBranch.Entry where
  id := "c16-324186650"
  G := PortBatch.entry324186650.tree
  pivot := 2
  outgoing := true
  threshold := 5
  strong := fun t h => by exact @m324186650v2Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case324186650) R law room
    · exact m324186650v2Outstrong t h R law (by omega)

def g240 : Edges 14 := [(0,1), (2,1), (3,2), (4,2), (5,1), (6,5), (7,6), (8,5), (9,5), (10,0), (10,11), (12,11), (12,13)]

def g241 : Edges 13 := [(0,1), (2,1), (3,2), (4,2), (5,1), (6,5), (7,6), (8,5), (9,5), (11,10), (11,12)]

def g242 : Edges 10 := [(0,1), (2,1), (3,2), (4,2), (5,1), (6,5), (7,6), (8,5), (9,5)]

def g243 : Edges 5 := [(0,1), (2,1), (3,2), (4,2)]

theorem boundg243 : Universal (edge g243) 5 :=
  LeafCertificates.relabel g243 PortBatch.g358 ([2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

def g242p5 : Rule (edge g242) :=
  labelled_rule g242 g235 g243 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 5 (by exact @boundg235) (by exact @boundg243) (by decide) (by decide)

def g242p2 : Rule (edge g242) :=
  labelled_rule g242 g30 g238 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 9 (by exact @boundg30) (by exact @boundg238) (by decide) (by decide)

theorem boundg242 : Universal (edge g242) 13 :=
  by_window ([g242p5, g242p2] : List (Rule (edge g242))).get 13 2 5 (by decide) (by decide)

theorem boundg241 : Universal (edge g241) 14 :=
  combine_pieces g241 g242 g208 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2]).get
    13 4 (by exact @boundg242) (by exact @boundg208) (by decide) (by decide)

def g240p10 : Rule (edge g240) :=
  labelled_rule g240 g18 g241 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg18) (by exact @boundg241) (by decide) (by decide)

def g244 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,5), (7,4), (8,4)]

theorem boundg244 : Universal (edge g244) 12 :=
  LeafCertificates.relabel g244 PortBatch.g773 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg773) (by decide)

def g240p0 : Rule (edge g240) :=
  labelled_rule g240 g209 g244 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 12 (by exact @boundg209) (by exact @boundg244) (by decide) (by decide)

theorem boundg240 : Universal (edge g240) 24 :=
  by_window ([g240p10, g240p0] : List (Rule (edge g240))).get 24 0 12 (by decide) (by decide)

private def m324186650v3Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m324186650v3Outforward (t : ℕ) (h : 10≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry324186650.tree) 3 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=3) (L:=edge g0) (F:=edge g240) ⟨m324186650v3Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg240) t R law
  rw [Fintype.card_fin]; omega

private theorem m324186650v3Outstrong (t : ℕ) (h : 10≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry324186650.tree) 3 true t) (29+2*t) := by exact @m324186650v3Outforward t h
noncomputable def m324186650v3Out : MixedBranch.Entry where
  id := "c16-324186650"
  G := PortBatch.entry324186650.tree
  pivot := 3
  outgoing := true
  threshold := 10
  strong := fun t h => by exact @m324186650v3Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 3 true (by exact @PortBatch.case324186650) R law room
    · exact m324186650v3Outstrong t h R law (by omega)

private def m324186650v7Outmap : Fin 16 → Fin 4 ⊕ (Fin 11 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
private theorem m324186650v7Outforward (t : ℕ) (h : 5≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry324186650.tree) 7 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=7) (L:=edge g235) (F:=edge g236) ⟨m324186650v7Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg235) (by exact @boundg236) t R law
  rw [Fintype.card_fin]; omega

private theorem m324186650v7Outstrong (t : ℕ) (h : 5≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry324186650.tree) 7 true t) (29+2*t) := by exact @m324186650v7Outforward t h
noncomputable def m324186650v7Out : MixedBranch.Entry where
  id := "c16-324186650"
  G := PortBatch.entry324186650.tree
  pivot := 7
  outgoing := true
  threshold := 5
  strong := fun t h => by exact @m324186650v7Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 7 true (by exact @PortBatch.case324186650) R law room
    · exact m324186650v7Outstrong t h R law (by omega)

def g245 : Edges 14 := [(0,1), (2,1), (3,2), (4,3), (5,2), (6,2), (7,1), (8,7), (9,7), (10,0), (10,11), (12,11), (12,13)]

theorem boundg245 : Universal (edge g245) 24 :=
  LeafCertificates.relabel g245 g240 ([0, 1, 5, 6, 7, 8, 9, 2, 3, 4, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @boundg240) (by decide)

private def m324186650v8Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m324186650v8Outforward (t : ℕ) (h : 10≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry324186650.tree) 8 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=8) (L:=edge g0) (F:=edge g245) ⟨m324186650v8Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg245) t R law
  rw [Fintype.card_fin]; omega

private theorem m324186650v8Outstrong (t : ℕ) (h : 10≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry324186650.tree) 8 true t) (29+2*t) := by exact @m324186650v8Outforward t h
noncomputable def m324186650v8Out : MixedBranch.Entry where
  id := "c16-324186650"
  G := PortBatch.entry324186650.tree
  pivot := 8
  outgoing := true
  threshold := 10
  strong := fun t h => by exact @m324186650v8Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 8 true (by exact @PortBatch.case324186650) R law room
    · exact m324186650v8Outstrong t h R law (by omega)

def g246 : Edges 13 := [(0,1), (0,6), (0,9), (2,1), (2,3), (2,4), (2,5), (6,7), (8,7), (10,9), (11,9), (12,9)]

def g247 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,6), (7,6)]

theorem boundg247 : Universal (edge g247) 9 :=
  LeafCertificates.relabel g247 g227 ([0, 4, 5, 6, 7, 2, 1, 3]).get false (by decide) (by decide) (by exact @boundg227) (by decide)

noncomputable def a6roles : Fin 13 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 8 3 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g246) :=
  PortOrder.labelled g246 (PortOrder.four 0 8 3 0) (PortOrder.four 0 9 3 0) (PortOrder.four 0 9 11 0)
    (PortOrder.forests g18 g247 g13 g18) (PortOrder.four_bounds g18 g247 g13 g18 (by exact @boundg18) (by exact @boundg247) (by exact @boundg13) (by exact @boundg18))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g246.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g18 g247 g13 g18) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg246 : Universal (edge g246) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g246))).get ([a6] : List (PortOrder.Rule (edge g246))).get 24 12 (by decide) (by decide) (by decide)

private def m326495956v2Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
private theorem m326495956v2Outforward (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry326495956.tree) 2 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=2) (L:=edge g213) (F:=edge g246) ⟨m326495956v2Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg213) (by exact @boundg246) t R law
  rw [Fintype.card_fin]; omega

private theorem m326495956v2Outstrong (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry326495956.tree) 2 true t) (29+2*t) := by exact @m326495956v2Outforward t h
noncomputable def m326495956v2Out : MixedBranch.Entry where
  id := "c16-326495956"
  G := PortBatch.entry326495956.tree
  pivot := 2
  outgoing := true
  threshold := 11
  strong := fun t h => by exact @m326495956v2Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case326495956) R law room
    · exact m326495956v2Outstrong t h R law (by omega)

def g248 : Edges 13 := [(1,0), (1,2), (1,5), (2,3), (4,3), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (9,12)]

theorem boundg248 : Universal (edge g248) 24 :=
  LeafCertificates.relabel g248 g246 ([1, 0, 6, 7, 8, 9, 10, 11, 12, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg246) (by decide)

def g249 : Edges 16 := [(1,0), (1,2), (1,5), (2,3), (4,3), (6,5), (7,5), (8,5), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (12,15)]

private def m326495956v9Inmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
private theorem m326495956v9Inforward (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge g249) 9 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=9) (L:=edge g213) (F:=edge g248) ⟨m326495956v9Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg213) (by exact @boundg248) t R law
  rw [Fintype.card_fin]; omega

private theorem m326495956v9Instrong (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry326495956.tree) 9 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry326495956.tree) (edge g249) 9 t (29+2*t) (by decide) (by exact @m326495956v9Inforward t h)
noncomputable def m326495956v9In : MixedBranch.Entry where
  id := "c16-326495956"
  G := PortBatch.entry326495956.tree
  pivot := 9
  outgoing := false
  threshold := 11
  strong := fun t h => by exact @m326495956v9Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 9 false (by exact @PortBatch.case326495956) R law room
    · exact m326495956v9Instrong t h R law (by omega)

def g250 : Edges 13 := [(0,1), (0,6), (0,9), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (10,9), (11,9), (12,9)]

def g251 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (6,5), (7,5), (8,5)]

theorem boundg251 : Universal (edge g251) 11 :=
  LeafCertificates.relabel g251 g230 ([0, 5, 6, 7, 8, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @boundg230) (by decide)

noncomputable def a7roles : Fin 13 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 9 2 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 9)⟩, .inr ⟨(false,true),(1 : Fin 9)⟩, .inr ⟨(false,true),(2 : Fin 9)⟩, .inr ⟨(false,true),(3 : Fin 9)⟩, .inr ⟨(false,true),(4 : Fin 9)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(5 : Fin 9)⟩, .inr ⟨(false,true),(6 : Fin 9)⟩, .inr ⟨(false,true),(7 : Fin 9)⟩, .inr ⟨(false,true),(8 : Fin 9)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g250) :=
  PortOrder.labelled g250 (PortOrder.four 0 9 2 0) (PortOrder.four 0 11 2 0) (PortOrder.four 0 11 11 0)
    (PortOrder.forests g18 g251 g213 g18) (PortOrder.four_bounds g18 g251 g213 g18 (by exact @boundg18) (by exact @boundg251) (by exact @boundg213) (by exact @boundg18))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g250.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g18 g251 g213 g18) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg250 : Universal (edge g250) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g250))).get ([a7] : List (PortOrder.Rule (edge g250))).get 24 12 (by decide) (by decide) (by decide)

private def m326495960v2Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
private theorem m326495960v2Outforward (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry326495960.tree) 2 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=2) (L:=edge g213) (F:=edge g250) ⟨m326495960v2Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg213) (by exact @boundg250) t R law
  rw [Fintype.card_fin]; omega

private theorem m326495960v2Outstrong (t : ℕ) (h : 11≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry326495960.tree) 2 true t) (29+2*t) := by exact @m326495960v2Outforward t h
noncomputable def m326495960v2Out : MixedBranch.Entry where
  id := "c16-326495960"
  G := PortBatch.entry326495960.tree
  pivot := 2
  outgoing := true
  threshold := 11
  strong := fun t h => by exact @m326495960v2Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case326495960) R law room
    · exact m326495960v2Outstrong t h R law (by omega)

def g252 : Edges 13 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,0), (7,0), (9,8), (10,8), (11,8), (12,8)]

theorem boundg252 : Universal (edge g252) 16 :=
  LeafCertificates.relabel g252 PortBatch.g826 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @PortBatch.boundg826) (by decide)

private def m329254634v0Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1]).get
private theorem m329254634v0Outforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry329254634.tree) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g30) (F:=edge g252) ⟨m329254634v0Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg30) (by exact @boundg252) t R law
  rw [Fintype.card_fin]; omega

private theorem m329254634v0Outstrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry329254634.tree) 0 true t) (29+2*t) := by exact @m329254634v0Outforward t h
noncomputable def m329254634v0Out : MixedBranch.Entry where
  id := "c16-329254634"
  G := PortBatch.entry329254634.tree
  pivot := 0
  outgoing := true
  threshold := 3
  strong := fun t h => by exact @m329254634v0Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case329254634) R law room
    · exact m329254634v0Outstrong t h R law (by omega)

def g253 : Edges 13 := [(0,6), (0,7), (1,0), (2,1), (3,1), (4,1), (5,1), (8,9), (8,10), (8,11), (8,12)]

theorem boundg253 : Universal (edge g253) 16 :=
  LeafCertificates.relabel g253 PortBatch.g836 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get true (by decide) (by decide) (by exact @PortBatch.boundg836) (by decide)

def g254 : Edges 16 := [(0,1), (0,9), (1,7), (1,8), (2,1), (3,2), (4,2), (5,2), (6,2), (9,10), (9,11), (9,12), (9,13), (14,0), (15,0)]

private def m329254970v0Inmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1]).get
private theorem m329254970v0Inforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge g254) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g30) (F:=edge g253) ⟨m329254970v0Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg30) (by exact @boundg253) t R law
  rw [Fintype.card_fin]; omega

private theorem m329254970v0Instrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry329254970.tree) 0 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry329254970.tree) (edge g254) 0 t (29+2*t) (by decide) (by exact @m329254970v0Inforward t h)
noncomputable def m329254970v0In : MixedBranch.Entry where
  id := "c16-329254970"
  G := PortBatch.entry329254970.tree
  pivot := 0
  outgoing := false
  threshold := 3
  strong := fun t h => by exact @m329254970v0Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 false (by exact @PortBatch.case329254970) R law room
    · exact m329254970v0Instrong t h R law (by omega)

def g255 : Edges 13 := [(0,11), (0,12), (1,2), (1,3), (1,4), (1,5), (6,0), (7,6), (8,6), (9,6), (10,6)]

theorem boundg255 : Universal (edge g255) 16 :=
  LeafCertificates.relabel g255 g253 ([0, 8, 9, 10, 11, 12, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg253) (by decide)

private def m329254970v1Outmap : Fin 16 → Fin 2 ⊕ (Fin 13 ⊕ Unit) := ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
private theorem m329254970v1Outforward (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry329254970.tree) 1 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=1) (L:=edge g30) (F:=edge g255) ⟨m329254970v1Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg30) (by exact @boundg255) t R law
  rw [Fintype.card_fin]; omega

private theorem m329254970v1Outstrong (t : ℕ) (h : 3≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry329254970.tree) 1 true t) (29+2*t) := by exact @m329254970v1Outforward t h
noncomputable def m329254970v1Out : MixedBranch.Entry where
  id := "c16-329254970"
  G := PortBatch.entry329254970.tree
  pivot := 1
  outgoing := true
  threshold := 3
  strong := fun t h => by exact @m329254970v1Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 1 true (by exact @PortBatch.case329254970) R law room
    · exact m329254970v1Outstrong t h R law (by omega)

def g256 : Edges 11 := [(0,1), (0,4), (1,2), (1,3), (4,5), (4,6), (4,7), (4,8), (9,0), (10,0)]

def g257 : Edges 6 := [(0,1), (1,2), (1,3), (4,0), (5,0)]

theorem boundg257 : Universal (edge g257) 8 :=
  LeafCertificates.relabel g257 PortBatch.g847 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

def g256p4 : Rule (edge g256) :=
  labelled_rule g256 g257 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5]).get
    8 4 (by exact @boundg257) (by exact @boundg21) (by decide) (by decide)

def g258 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,0), (7,0)]

theorem boundg258 : Universal (edge g258) 12 :=
  LeafCertificates.relabel g258 PortBatch.g837 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg837) (by decide)

def g256p1 : Rule (edge g256) :=
  labelled_rule g256 g258 g30 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 2 (by exact @boundg258) (by exact @boundg30) (by decide) (by decide)

def g259 : Edges 10 := [(0,1), (0,3), (1,2), (3,4), (3,5), (3,6), (3,7), (8,0), (9,0)]

theorem boundg259 : Universal (edge g259) 14 :=
  LeafCertificates.relabel g259 PortBatch.g886 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PortBatch.boundg886) (by decide)

def g256p2 : Rule (edge g256) :=
  labelled_rule g256 g259 g18 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg259) (by exact @boundg18) (by decide) (by decide)

theorem boundg256 : Universal (edge g256) 16 :=
  by_window ([g256p4, g256p1, g256p2] : List (Rule (edge g256))).get 16 8 0 (by decide) (by decide)

private def m329254970v2Inmap : Fin 16 → Fin 4 ⊕ (Fin 11 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
private theorem m329254970v2Inforward (t : ℕ) (h : 5≤t) : Universal (LeafTransfer.Add (edge g254) 2 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=2) (L:=edge g21) (F:=edge g256) ⟨m329254970v2Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg21) (by exact @boundg256) t R law
  rw [Fintype.card_fin]; omega

private theorem m329254970v2Instrong (t : ℕ) (h : 5≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry329254970.tree) 2 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry329254970.tree) (edge g254) 2 t (29+2*t) (by decide) (by exact @m329254970v2Inforward t h)
noncomputable def m329254970v2In : MixedBranch.Entry where
  id := "c16-329254970"
  G := PortBatch.entry329254970.tree
  pivot := 2
  outgoing := false
  threshold := 5
  strong := fun t h => by exact @m329254970v2Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 2 false (by exact @PortBatch.case329254970) R law room
    · exact m329254970v2Instrong t h R law (by omega)

def g260 : Edges 11 := [(0,9), (0,10), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (7,1), (8,1)]

theorem boundg260 : Universal (edge g260) 16 :=
  LeafCertificates.relabel g260 g256 ([1, 0, 4, 5, 6, 7, 8, 9, 10, 2, 3]).get false (by decide) (by decide) (by exact @boundg256) (by decide)

private def m329254970v9Outmap : Fin 16 → Fin 4 ⊕ (Fin 11 ⊕ Unit) := ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9), .inr (.inl 10)]).get
private theorem m329254970v9Outforward (t : ℕ) (h : 5≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry329254970.tree) 9 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=9) (L:=edge g21) (F:=edge g260) ⟨m329254970v9Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg21) (by exact @boundg260) t R law
  rw [Fintype.card_fin]; omega

private theorem m329254970v9Outstrong (t : ℕ) (h : 5≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry329254970.tree) 9 true t) (29+2*t) := by exact @m329254970v9Outforward t h
noncomputable def m329254970v9Out : MixedBranch.Entry where
  id := "c16-329254970"
  G := PortBatch.entry329254970.tree
  pivot := 9
  outgoing := true
  threshold := 5
  strong := fun t h => by exact @m329254970v9Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 9 true (by exact @PortBatch.case329254970) R law room
    · exact m329254970v9Outstrong t h R law (by omega)

def g261 : Edges 14 := [(0,7), (1,0), (1,2), (1,3), (1,4), (1,5), (6,0), (9,8), (10,8), (11,8), (12,8)]

theorem boundg261 : Universal (edge g261) 16 :=
  LeafCertificates.relabel g261 PortBatch.g896 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @PortBatch.boundg896) (by decide)

def g262 : Edges 16 := [(0,1), (0,9), (0,15), (1,8), (2,1), (2,3), (2,4), (2,5), (2,6), (7,1), (10,9), (11,9), (12,9), (13,9), (14,0)]

private def m329255004v0Inmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
private theorem m329255004v0Inforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge g262) 0 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=0) (L:=edge g0) (F:=edge g261) ⟨m329255004v0Inmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg261) t R law
  rw [Fintype.card_fin]; omega

private theorem m329255004v0Instrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry329255004.tree) 0 false t) (29+2*t) := by exact @MixedBranch.reverse_add _ (edge PortBatch.entry329255004.tree) (edge g262) 0 t (29+2*t) (by decide) (by exact @m329255004v0Inforward t h)
noncomputable def m329255004v0In : MixedBranch.Entry where
  id := "c16-329255004"
  G := PortBatch.entry329255004.tree
  pivot := 0
  outgoing := false
  threshold := 2
  strong := fun t h => by exact @m329255004v0Instrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 0 false (by exact @PortBatch.case329255004) R law room
    · exact m329255004v0Instrong t h R law (by omega)

def g263 : Edges 14 := [(0,12), (2,1), (3,1), (4,1), (5,1), (7,0), (7,8), (7,9), (7,10), (7,11), (13,0)]

theorem boundg263 : Universal (edge g263) 16 :=
  LeafCertificates.relabel g263 g261 ([0, 8, 9, 10, 11, 12, 13, 1, 2, 3, 4, 5, 7, 6]).get false (by decide) (by decide) (by exact @boundg261) (by decide)

private def m329255004v1Outmap : Fin 16 → Fin 1 ⊕ (Fin 14 ⊕ Unit) := ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
private theorem m329255004v1Outforward (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry329255004.tree) 1 true t) (29+2*t) := by
  intro V _ R law room; apply MixedBranch.grow (p:=1) (L:=edge g0) (F:=edge g263) ⟨m329255004v1Outmap,by decide⟩ rfl
    (by decide) (by exact @boundg0) (by exact @boundg263) t R law
  rw [Fintype.card_fin]; omega

private theorem m329255004v1Outstrong (t : ℕ) (h : 2≤t) : Universal (LeafTransfer.Add (edge PortBatch.entry329255004.tree) 1 true t) (29+2*t) := by exact @m329255004v1Outforward t h
noncomputable def m329255004v1Out : MixedBranch.Entry where
  id := "c16-329255004"
  G := PortBatch.entry329255004.tree
  pivot := 1
  outgoing := true
  threshold := 2
  strong := fun t h => by exact @m329255004v1Outstrong t h
  sumner := by
    intro t ok V _ R law room; rcases ok with rfl|h
    · exact LeafCertificates.add_zero 1 true (by exact @PortBatch.case329255004) R law room
    · exact m329255004v1Outstrong t h R law (by omega)

noncomputable def mixed : List MixedBranch.Entry := [m028385210v0Out, m028385210v1In, m028385210v8In, m028385210v9Out, m028385211v0Out, m028385211v1In, m028385211v8In, m028385211v9Out, m028385212v0Out, m028385212v1In, m028385212v8In, m028385212v9Out, m028385220v0Out, m028385220v1In, m028385220v2Out, m028385220v8In, m028385220v9Out, m028385221v0Out, m028385221v1In, m028385221v2Out, m028385221v8In, m028385221v9Out, m028385228v0Out, m028385228v1In, m028385228v2Out, m028385228v8In, m028385228v9Out, m028385229v0Out, m028385229v1In, m028385229v2Out, m028385229v8In, m028385229v9Out, m028385236v0Out, m028385236v1In, m028385236v2Out, m028385236v8In, m028385236v9Out, m028387620v0Out, m028387620v1In, m028387620v2Out, m028387620v9Out, m028387621v0Out, m028387621v1In, m028387621v2Out, m028387621v9Out, m028387622v0Out, m028387622v1In, m028387622v2Out, m028387622v9Out, m028388366v0In, m028388366v1Out, m028388366v9In, m028388367v0In, m028388367v1Out, m028388367v9In, m028388368v0In, m028388368v1Out, m124415561v8Out, m125393889v13Out, m125393898v8Out, m125393898v13Out, m125394025v13Out, m125394034v8Out, m125394034v13Out, m125394296v3Out, m125394297v3Out, m125394297v13Out, m125394306v3Out, m125394306v8Out, m125394306v13Out, m125432669v6Out, m206679362v0Out, m214468140v3In, m215010824v7Out, m215011848v0Out, m215011848v7Out, m224681313v9Out, m314892748v0Out, m314892748v7Out, m320113268v9Out, m320113308v9Out, m324186650v0Out, m324186650v2Out, m324186650v3Out, m324186650v7Out, m324186650v8Out, m326495956v2Out, m326495956v9In, m326495960v2Out, m329254634v0Out, m329254970v0In, m329254970v1Out, m329254970v2In, m329254970v9Out, m329255004v0In, m329255004v1Out]
theorem all_mixed (i : Fin 96) (t : ℕ) (h : (mixed.get i).threshold≤t) : Universal (LeafTransfer.Add (edge (mixed.get i).G) (mixed.get i).pivot (mixed.get i).outgoing t) (29+2*t) := by intro V _ R ht room; exact (mixed.get i).strong t h R ht room

end SumnerLocal.ThreeArmBounds.Pivot.CatalogMixed
