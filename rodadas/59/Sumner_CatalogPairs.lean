import Sumner_LeafCertificates
import Sumner_TwoPivotCriterion

namespace SumnerLocal.ThreeArmBounds.Pivot.CatalogPairs
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open Finset LeafTransfer MixedBrooms.Attachment.Graft
private instance {U W : Type} {D : U → U → Prop} {E : W → W → Prop}
    [DecidableRel D] [DecidableRel E] : DecidableRel (ForestBudget.Split D E) := by
  rintro (i|i) (j|j) <;> unfold ForestBudget.Split <;> infer_instance
structure Entry where
  id : String
  G : Edges 16
  p : Fin 16
  q : Fin 16
  certified : ∀ r s,Universal (Add (Add (edge G) p false r) (.inl q) true s) (30+2*r+2*s)

def g0 : Edges 11 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7)]

def g1 : Edges 4 := []

def g2 : Edges 10 := [(1,0), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8), (9,6)]

def g3 : Edges 0 := []

def g4 : Edges 10 := [(1,0), (1,2), (3,2), (3,4), (3,5), (7,6), (7,8), (9,6)]

theorem boundg3 : Universal (edge g3) 0 :=
  LeafCertificates.relabel g3 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g5 : Edges 6 := [(1,0), (1,2), (3,2), (3,4), (3,5)]

def g6 : Edges 4 := [(1,0), (1,2), (3,0)]

def g7 : Edges 5 := [(1,0), (1,2)]

def g8 : Edges 3 := [(1,0), (1,2)]

def g9 : Edges 2 := []

theorem boundg8 : Universal (edge g8) 4 :=
  LeafCertificates.relabel g8 PortPilot.g36 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg9 : Universal (edge g9) 2 :=
  LeafCertificates.relabel g9 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg7 : Universal (edge g7) 5 :=
  combine_pieces g7 g8 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1]).get
    4 2 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

def g5p3 : Rule (edge g5) :=
  labelled_rule g5 g3 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg7) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 10 :=
  by_window ([g5p3] : List (Rule (edge g5))).get 10 0 5 (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 4 :=
  LeafCertificates.relabel g6 PortBatch.g8 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem boundg4 : Universal (edge g4) 10 :=
  combine_pieces g4 g5 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g0p6 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem boundg0 : Universal (edge g0) 20 :=
  by_window ([g0p6] : List (Rule (edge g0))).get 20 0 10 (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 4 :=
  LeafCertificates.relabel g1 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg2 : Universal (edge g2) 12 :=
  LeafCertificates.relabel g2 PortBatch.g3 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg3) (by decide)

private def k013945478v3x2Pmap : Fin 16 → Option (Fin 11 ⊕ Fin 4) := ([some (.inl 0), some (.inl 1), some (.inl 2), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inl 8), some (.inl 9), some (.inl 10)]).get
private def k013945478v3x2Pcut : Cut (edge PortBatch.entry013945478.tree) 3 false (ForestBudget.Split (edge g0) (edge g1)) :=
  ⟨⟨k013945478v3x2Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k013945478v3x2Pkeep : Finset (Fin 16) := {3,2,4,5,6,7}
private theorem k013945478v3x2Psafe : ∀ i∈k013945478v3x2Pkeep,i=3 ∨ orient (edge PortBatch.entry013945478.tree) (!false) 3 i := by unfold orient; decide

private theorem k013945478v3x2Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry013945478.tree) 3 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g0) (edge g1)) 20 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg0) (by exact @boundg1) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k013945478v3x2Pcut (by exact @PortBatch.case013945478) (by exact @forest) k013945478v3x2Pkeep k013945478v3x2Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k013945478v3x2Pkeep.card=6 by decide]; omega

private theorem k013945478v3x2Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g0) (edge g1)) (.inl 2) true s) (max (20+2*s) (20+s)) := by
  let cut := LeafCertificates.cut g0 2 true g2 (by decide)
  let keep : Finset (Fin 11) := {2,1,3}
  have safe : ∀ i∈keep,i=2 ∨ orient (edge g0) (!true) 2 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g1) cut keep safe (by exact @boundg0) (by exact @boundg2) (by exact @boundg1) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

def g10 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

theorem boundg10 : Universal (edge g10) 8 :=
  LeafCertificates.relabel g10 PortBatch.g84 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

private def k013945478v3x2Qmap : Fin 16 → Option (Fin 5 ⊕ Fin 10) := ([some (.inr 0), some (.inr 1), none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inr 7), some (.inr 8), some (.inr 9)]).get
private def k013945478v3x2Qcut : Cut (edge PortBatch.entry013945478.tree) 2 true (ForestBudget.Split (edge g10) (edge g2)) :=
  ⟨⟨k013945478v3x2Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k013945478v3x2Qkeep : Finset (Fin 16) := {2,1,3,8}
private theorem k013945478v3x2Qsafe : ∀ i∈k013945478v3x2Qkeep,i=2 ∨ orient (edge PortBatch.entry013945478.tree) (!true) 2 i := by unfold orient; decide

private theorem k013945478v3x2Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry013945478.tree) 2 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g10) (edge g2)) 17 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg10) (by exact @boundg2) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k013945478v3x2Qcut (by exact @PortBatch.case013945478) (by exact @forest) k013945478v3x2Qkeep k013945478v3x2Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k013945478v3x2Qkeep.card=4 by decide]; omega

private theorem k013945478v3x2Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g10) (edge g2)) (.inl 0) false s) (max (8+2*s) (17+s)) := by
  let cut := LeafCertificates.cut g10 0 false g1 (by decide)
  let keep : Finset (Fin 5) := {0,1,2,3,4}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g10) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g2) cut keep safe (by exact @boundg10) (by exact @boundg1) (by exact @boundg2) s R ht
  rw [Fintype.card_fin,show keep.card=5 by decide]; exact room

theorem pair013945478v3x2 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry013945478.tree) 3 false r) (.inl 2) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k013945478v3x2Pcut k013945478v3x2Qcut (.inl 2) (.inl 0) rfl rfl k013945478v3x2Pkeep k013945478v3x2Qkeep k013945478v3x2Psafe k013945478v3x2Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (20+2*s) (20+s)) (max (8+2*r) (17+r))
    (by exact @k013945478v3x2Paxis r) (by exact @k013945478v3x2Qaxis s) (by exact @k013945478v3x2Pforest s) (by exact @k013945478v3x2Qforest r) _ R ht room
  rw [Fintype.card_fin,show k013945478v3x2Pkeep.card=6 by decide,show k013945478v3x2Qkeep.card=4 by decide]; omega

noncomputable def item013945478v3x2 : Entry := ⟨"c16-013945478",PortBatch.entry013945478.tree,3,2,fun r s => by exact @pair013945478v3x2 r s⟩

def g11 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g12 : Edges 10 := [(0,1), (0,5), (3,2), (4,2), (6,5), (6,7), (6,8), (9,5)]

theorem boundg11 : Universal (edge g11) 8 :=
  LeafCertificates.relabel g11 g10 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg10) (by decide)

theorem boundg12 : Universal (edge g12) 12 :=
  LeafCertificates.relabel g12 PortBatch.g12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg12) (by decide)

private def k013956359v2x3Pmap : Fin 16 → Option (Fin 5 ⊕ Fin 10) := ([some (.inr 0), some (.inr 1), none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inr 7), some (.inr 8), some (.inr 9)]).get
private def k013956359v2x3Pcut : Cut (edge PortBatch.entry013956359.tree) 2 false (ForestBudget.Split (edge g11) (edge g12)) :=
  ⟨⟨k013956359v2x3Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k013956359v2x3Pkeep : Finset (Fin 16) := {2,1,3,8}
private theorem k013956359v2x3Psafe : ∀ i∈k013956359v2x3Pkeep,i=2 ∨ orient (edge PortBatch.entry013956359.tree) (!false) 2 i := by unfold orient; decide

private theorem k013956359v2x3Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry013956359.tree) 2 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g11) (edge g12)) 17 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg11) (by exact @boundg12) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k013956359v2x3Pcut (by exact @PortBatch.case013956359) (by exact @forest) k013956359v2x3Pkeep k013956359v2x3Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k013956359v2x3Pkeep.card=4 by decide]; omega

private theorem k013956359v2x3Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g11) (edge g12)) (.inl 0) true s) (max (8+2*s) (17+s)) := by
  let cut := LeafCertificates.cut g11 0 true g1 (by decide)
  let keep : Finset (Fin 5) := {0,1,2,3,4}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g11) (!true) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g12) cut keep safe (by exact @boundg11) (by exact @boundg1) (by exact @boundg12) s R ht
  rw [Fintype.card_fin,show keep.card=5 by decide]; exact room

def g13 : Edges 11 := [(0,1), (0,6), (2,1), (2,3), (4,3), (5,3), (7,6), (7,8), (7,9), (10,6)]

def g14 : Edges 10 := [(0,1), (2,1), (2,3), (4,3), (5,3), (6,7), (6,8)]

def g15 : Edges 6 := [(0,1), (2,1), (2,3), (4,3), (5,3)]

def g16 : Edges 4 := [(0,1), (0,2)]

theorem boundg15 : Universal (edge g15) 10 :=
  LeafCertificates.relabel g15 g5 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg5) (by decide)

theorem boundg16 : Universal (edge g16) 4 :=
  LeafCertificates.relabel g16 PortBatch.g550 ([1, 2, 3, 0]).get true (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

theorem boundg14 : Universal (edge g14) 10 :=
  combine_pieces g14 g15 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @boundg15) (by exact @boundg16) (by decide) (by decide)

def g13p6 : Rule (edge g13) :=
  labelled_rule g13 g14 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg14) (by exact @boundg3) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 20 :=
  by_window ([g13p6] : List (Rule (edge g13))).get 20 10 0 (by decide) (by decide)

private def k013956359v2x3Qmap : Fin 16 → Option (Fin 11 ⊕ Fin 4) := ([some (.inl 0), some (.inl 1), some (.inl 2), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inl 8), some (.inl 9), some (.inl 10)]).get
private def k013956359v2x3Qcut : Cut (edge PortBatch.entry013956359.tree) 3 true (ForestBudget.Split (edge g13) (edge g1)) :=
  ⟨⟨k013956359v2x3Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k013956359v2x3Qkeep : Finset (Fin 16) := {3,2,4,5,6,7}
private theorem k013956359v2x3Qsafe : ∀ i∈k013956359v2x3Qkeep,i=3 ∨ orient (edge PortBatch.entry013956359.tree) (!true) 3 i := by unfold orient; decide

private theorem k013956359v2x3Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry013956359.tree) 3 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g13) (edge g1)) 20 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg13) (by exact @boundg1) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k013956359v2x3Qcut (by exact @PortBatch.case013956359) (by exact @forest) k013956359v2x3Qkeep k013956359v2x3Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k013956359v2x3Qkeep.card=6 by decide]; omega

private theorem k013956359v2x3Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g13) (edge g1)) (.inl 2) false s) (max (20+2*s) (20+s)) := by
  let cut := LeafCertificates.cut g13 2 false g12 (by decide)
  let keep : Finset (Fin 11) := {2,1,3}
  have safe : ∀ i∈keep,i=2 ∨ orient (edge g13) (!false) 2 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g1) cut keep safe (by exact @boundg13) (by exact @boundg12) (by exact @boundg1) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair013956359v2x3 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry013956359.tree) 2 false r) (.inl 3) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k013956359v2x3Pcut k013956359v2x3Qcut (.inl 0) (.inl 2) rfl rfl k013956359v2x3Pkeep k013956359v2x3Qkeep k013956359v2x3Psafe k013956359v2x3Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (8+2*s) (17+s)) (max (20+2*r) (20+r))
    (by exact @k013956359v2x3Paxis r) (by exact @k013956359v2x3Qaxis s) (by exact @k013956359v2x3Pforest s) (by exact @k013956359v2x3Qforest r) _ R ht room
  rw [Fintype.card_fin,show k013956359v2x3Pkeep.card=4 by decide,show k013956359v2x3Qkeep.card=6 by decide]; omega

noncomputable def item013956359v2x3 : Entry := ⟨"c16-013956359",PortBatch.entry013956359.tree,2,3,fun r s => by exact @pair013956359v2x3 r s⟩

def g17 : Edges 8 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2)]

def g18 : Edges 7 := [(0,1), (2,1), (3,1), (5,4), (6,4)]

def g19 : Edges 7 := [(1,0), (2,3), (2,4), (2,5)]

theorem boundg17 : Universal (edge g17) 14 :=
  LeafCertificates.relabel g17 PortBatch.g21 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg21) (by decide)

theorem boundg18 : Universal (edge g18) 8 :=
  LeafCertificates.relabel g18 PortBatch.g655 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg19 : Universal (edge g19) 7 :=
  LeafCertificates.relabel g19 PortBatch.g918 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg918) (by decide)

private def k016043136v8x2Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6)]).get
private def k016043136v8x2Pcut : Cut (edge PortBatch.entry016043136.tree) 8 false (ForestBudget.Split (edge g17) (edge g18)) :=
  ⟨⟨k016043136v8x2Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k016043136v8x2Pkeep : Finset (Fin 16) := {8,0,9,13}
private theorem k016043136v8x2Psafe : ∀ i∈k016043136v8x2Pkeep,i=8 ∨ orient (edge PortBatch.entry016043136.tree) (!false) 8 i := by unfold orient; decide

private theorem k016043136v8x2Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry016043136.tree) 8 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g17) (edge g18)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg17) (by exact @boundg18) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k016043136v8x2Pcut (by exact @PortBatch.case016043136) (by exact @forest) k016043136v8x2Pkeep k016043136v8x2Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k016043136v8x2Pkeep.card=4 by decide]; omega

private theorem k016043136v8x2Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g17) (edge g18)) (.inl 2) true s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g17 2 true g19 (by decide)
  let keep : Finset (Fin 8) := {2,1,3,7}
  have safe : ∀ i∈keep,i=2 ∨ orient (edge g17) (!true) 2 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g18) cut keep safe (by exact @boundg17) (by exact @boundg19) (by exact @boundg18) s R ht
  rw [Fintype.card_fin,show keep.card=4 by decide]; exact room

def g20 : Edges 10 := [(1,0), (2,0), (2,3), (2,7), (3,4), (5,4), (6,4), (8,7), (9,7)]

def g21 : Edges 5 := [(0,1), (0,2), (0,3)]

def g22 : Edges 9 := [(1,0), (2,3), (4,3), (5,3), (7,6), (8,6)]

def g23 : Edges 4 := [(0,1), (2,1), (3,1)]

def g24 : Edges 5 := [(1,0), (3,2), (4,2)]

theorem boundg23 : Universal (edge g23) 6 :=
  LeafCertificates.relabel g23 PortPilot.g40 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg24 : Universal (edge g24) 5 :=
  LeafCertificates.relabel g24 PortPilot.g35 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg35) (by decide)

theorem boundg22 : Universal (edge g22) 9 :=
  combine_pieces g22 g23 g24 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4]).get
    6 5 (by exact @boundg23) (by exact @boundg24) (by decide) (by decide)

def g20p2 : Rule (edge g20) :=
  labelled_rule g20 g3 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg22) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 18 :=
  by_window ([g20p2] : List (Rule (edge g20))).get 18 0 9 (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 6 :=
  LeafCertificates.relabel g21 PortBatch.g446 ([2, 1, 3, 4, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

private def k016043136v8x2Qmap : Fin 16 → Option (Fin 10 ⊕ Fin 5) := ([some (.inl 0), some (.inl 1), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inl 8), some (.inl 9)]).get
private def k016043136v8x2Qcut : Cut (edge PortBatch.entry016043136.tree) 2 true (ForestBudget.Split (edge g20) (edge g21)) :=
  ⟨⟨k016043136v8x2Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k016043136v8x2Qkeep : Finset (Fin 16) := {2,1,3,7}
private theorem k016043136v8x2Qsafe : ∀ i∈k016043136v8x2Qkeep,i=2 ∨ orient (edge PortBatch.entry016043136.tree) (!true) 2 i := by unfold orient; decide

private theorem k016043136v8x2Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry016043136.tree) 2 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g20) (edge g21)) 18 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg20) (by exact @boundg21) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k016043136v8x2Qcut (by exact @PortBatch.case016043136) (by exact @forest) k016043136v8x2Qkeep k016043136v8x2Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k016043136v8x2Qkeep.card=4 by decide]; omega

private theorem k016043136v8x2Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g20) (edge g21)) (.inl 2) false s) (max (18+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g20 2 false g22 (by decide)
  let keep : Finset (Fin 10) := {2,0,3,7}
  have safe : ∀ i∈keep,i=2 ∨ orient (edge g20) (!false) 2 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g21) cut keep safe (by exact @boundg20) (by exact @boundg22) (by exact @boundg21) s R ht
  rw [Fintype.card_fin,show keep.card=4 by decide]; exact room

theorem pair016043136v8x2 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry016043136.tree) 8 false r) (.inl 2) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k016043136v8x2Pcut k016043136v8x2Qcut (.inl 2) (.inl 2) rfl rfl k016043136v8x2Pkeep k016043136v8x2Qkeep k016043136v8x2Psafe k016043136v8x2Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (14+2*s) (16+s)) (max (18+2*r) (16+r))
    (by exact @k016043136v8x2Paxis r) (by exact @k016043136v8x2Qaxis s) (by exact @k016043136v8x2Pforest s) (by exact @k016043136v8x2Qforest r) _ R ht room
  rw [Fintype.card_fin,show k016043136v8x2Pkeep.card=4 by decide,show k016043136v8x2Qkeep.card=4 by decide]; omega

noncomputable def item016043136v8x2 : Entry := ⟨"c16-016043136",PortBatch.entry016043136.tree,8,2,fun r s => by exact @pair016043136v8x2 r s⟩

def g25 : Edges 7 := [(1,0), (1,2), (1,3), (5,4), (6,4)]

theorem boundg25 : Universal (edge g25) 8 :=
  LeafCertificates.relabel g25 PortBatch.g652 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

private def k016043139v8x2Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6)]).get
private def k016043139v8x2Pcut : Cut (edge PortBatch.entry016043139.tree) 8 false (ForestBudget.Split (edge g17) (edge g25)) :=
  ⟨⟨k016043139v8x2Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k016043139v8x2Pkeep : Finset (Fin 16) := {8,0,9,13}
private theorem k016043139v8x2Psafe : ∀ i∈k016043139v8x2Pkeep,i=8 ∨ orient (edge PortBatch.entry016043139.tree) (!false) 8 i := by unfold orient; decide

private theorem k016043139v8x2Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry016043139.tree) 8 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g17) (edge g25)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg17) (by exact @boundg25) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k016043139v8x2Pcut (by exact @PortBatch.case016043139) (by exact @forest) k016043139v8x2Pkeep k016043139v8x2Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k016043139v8x2Pkeep.card=4 by decide]; omega

private theorem k016043139v8x2Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g17) (edge g25)) (.inl 2) true s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g17 2 true g19 (by decide)
  let keep : Finset (Fin 8) := {2,1,3,7}
  have safe : ∀ i∈keep,i=2 ∨ orient (edge g17) (!true) 2 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g25) cut keep safe (by exact @boundg17) (by exact @boundg19) (by exact @boundg25) s R ht
  rw [Fintype.card_fin,show keep.card=4 by decide]; exact room

def g26 : Edges 10 := [(1,0), (2,0), (2,3), (2,7), (4,3), (4,5), (4,6), (8,7), (9,7)]

def g27 : Edges 9 := [(1,0), (3,2), (3,4), (3,5), (7,6), (8,6)]

def g28 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg28 : Universal (edge g28) 6 :=
  LeafCertificates.relabel g28 g23 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg23) (by decide)

theorem boundg27 : Universal (edge g27) 9 :=
  combine_pieces g27 g28 g24 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4]).get
    6 5 (by exact @boundg28) (by exact @boundg24) (by decide) (by decide)

def g26p2 : Rule (edge g26) :=
  labelled_rule g26 g3 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg27) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 18 :=
  by_window ([g26p2] : List (Rule (edge g26))).get 18 0 9 (by decide) (by decide)

private def k016043139v8x2Qmap : Fin 16 → Option (Fin 10 ⊕ Fin 5) := ([some (.inl 0), some (.inl 1), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inl 8), some (.inl 9)]).get
private def k016043139v8x2Qcut : Cut (edge PortBatch.entry016043139.tree) 2 true (ForestBudget.Split (edge g26) (edge g21)) :=
  ⟨⟨k016043139v8x2Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k016043139v8x2Qkeep : Finset (Fin 16) := {2,1,3,7}
private theorem k016043139v8x2Qsafe : ∀ i∈k016043139v8x2Qkeep,i=2 ∨ orient (edge PortBatch.entry016043139.tree) (!true) 2 i := by unfold orient; decide

private theorem k016043139v8x2Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry016043139.tree) 2 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g26) (edge g21)) 18 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg26) (by exact @boundg21) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k016043139v8x2Qcut (by exact @PortBatch.case016043139) (by exact @forest) k016043139v8x2Qkeep k016043139v8x2Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k016043139v8x2Qkeep.card=4 by decide]; omega

private theorem k016043139v8x2Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g26) (edge g21)) (.inl 2) false s) (max (18+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g26 2 false g27 (by decide)
  let keep : Finset (Fin 10) := {2,0,3,7}
  have safe : ∀ i∈keep,i=2 ∨ orient (edge g26) (!false) 2 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g21) cut keep safe (by exact @boundg26) (by exact @boundg27) (by exact @boundg21) s R ht
  rw [Fintype.card_fin,show keep.card=4 by decide]; exact room

theorem pair016043139v8x2 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry016043139.tree) 8 false r) (.inl 2) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k016043139v8x2Pcut k016043139v8x2Qcut (.inl 2) (.inl 2) rfl rfl k016043139v8x2Pkeep k016043139v8x2Qkeep k016043139v8x2Psafe k016043139v8x2Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (14+2*s) (16+s)) (max (18+2*r) (16+r))
    (by exact @k016043139v8x2Paxis r) (by exact @k016043139v8x2Qaxis s) (by exact @k016043139v8x2Pforest s) (by exact @k016043139v8x2Qforest r) _ R ht room
  rw [Fintype.card_fin,show k016043139v8x2Pkeep.card=4 by decide,show k016043139v8x2Qkeep.card=4 by decide]; omega

noncomputable def item016043139v8x2 : Entry := ⟨"c16-016043139",PortBatch.entry016043139.tree,8,2,fun r s => by exact @pair016043139v8x2 r s⟩

def g29 : Edges 10 := [(0,8), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1), (9,0)]

def g30 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

def g31 : Edges 9 := [(0,7), (1,0), (6,1), (8,0)]

theorem boundg29 : Universal (edge g29) 15 :=
  LeafCertificates.relabel g29 PortBatch.g510 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg510) (by decide)

theorem boundg30 : Universal (edge g30) 7 :=
  LeafCertificates.relabel g30 PortBatch.g90 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem boundg31 : Universal (edge g31) 9 :=
  LeafCertificates.relabel g31 PortBatch.g511 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg511) (by decide)

private def k028388366v8x2Pmap : Fin 16 → Option (Fin 10 ⊕ Fin 5) := ([some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inl 8), some (.inl 9)]).get
private def k028388366v8x2Pcut : Cut (edge PortBatch.entry028388366.tree) 8 false (ForestBudget.Split (edge g29) (edge g30)) :=
  ⟨⟨k028388366v8x2Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k028388366v8x2Pkeep : Finset (Fin 16) := {8,0,9}
private theorem k028388366v8x2Psafe : ∀ i∈k028388366v8x2Pkeep,i=8 ∨ orient (edge PortBatch.entry028388366.tree) (!false) 8 i := by unfold orient; decide

private theorem k028388366v8x2Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry028388366.tree) 8 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g29) (edge g30)) 17 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg29) (by exact @boundg30) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k028388366v8x2Pcut (by exact @PortBatch.case028388366) (by exact @forest) k028388366v8x2Pkeep k028388366v8x2Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k028388366v8x2Pkeep.card=3 by decide]; omega

private theorem k028388366v8x2Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g29) (edge g30)) (.inl 2) true s) (max (15+2*s) (17+s)) := by
  let cut := LeafCertificates.cut g29 2 true g31 (by decide)
  let keep : Finset (Fin 10) := {2,1,3,4,5,6}
  have safe : ∀ i∈keep,i=2 ∨ orient (edge g29) (!true) 2 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g30) cut keep safe (by exact @boundg29) (by exact @boundg31) (by exact @boundg30) s R ht
  rw [Fintype.card_fin,show keep.card=6 by decide]; exact room

def g32 : Edges 11 := [(0,9), (1,0), (2,1), (3,0), (3,4), (4,5), (4,6), (7,4), (8,4), (10,0)]

def g33 : Edges 10 := [(0,8), (1,0), (2,1), (3,4), (3,5), (6,3), (7,3), (9,0)]

theorem boundg32 : Universal (edge g32) 15 :=
  LeafCertificates.relabel g32 PortBatch.g491 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg491) (by decide)

theorem boundg33 : Universal (edge g33) 10 :=
  LeafCertificates.relabel g33 PortBatch.g182 ([1, 0, 9, 4, 5, 6, 7, 8, 3, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg182) (by decide)

private def k028388366v8x2Qmap : Fin 16 → Option (Fin 11 ⊕ Fin 4) := ([some (.inl 0), some (.inl 1), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inl 8), some (.inl 9), some (.inl 10)]).get
private def k028388366v8x2Qcut : Cut (edge PortBatch.entry028388366.tree) 2 true (ForestBudget.Split (edge g32) (edge g1)) :=
  ⟨⟨k028388366v8x2Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k028388366v8x2Qkeep : Finset (Fin 16) := {2,1,3,4,5,6}
private theorem k028388366v8x2Qsafe : ∀ i∈k028388366v8x2Qkeep,i=2 ∨ orient (edge PortBatch.entry028388366.tree) (!true) 2 i := by unfold orient; decide

private theorem k028388366v8x2Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry028388366.tree) 2 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g32) (edge g1)) 15 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg32) (by exact @boundg1) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k028388366v8x2Qcut (by exact @PortBatch.case028388366) (by exact @forest) k028388366v8x2Qkeep k028388366v8x2Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k028388366v8x2Qkeep.card=6 by decide]; omega

private theorem k028388366v8x2Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g32) (edge g1)) (.inl 3) false s) (max (15+2*s) (18+s)) := by
  let cut := LeafCertificates.cut g32 3 false g33 (by decide)
  let keep : Finset (Fin 11) := {3,0,4}
  have safe : ∀ i∈keep,i=3 ∨ orient (edge g32) (!false) 3 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g1) cut keep safe (by exact @boundg32) (by exact @boundg33) (by exact @boundg1) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair028388366v8x2 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry028388366.tree) 8 false r) (.inl 2) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k028388366v8x2Pcut k028388366v8x2Qcut (.inl 2) (.inl 3) rfl rfl k028388366v8x2Pkeep k028388366v8x2Qkeep k028388366v8x2Psafe k028388366v8x2Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (15+2*s) (17+s)) (max (15+2*r) (18+r))
    (by exact @k028388366v8x2Paxis r) (by exact @k028388366v8x2Qaxis s) (by exact @k028388366v8x2Pforest s) (by exact @k028388366v8x2Qforest r) _ R ht room
  rw [Fintype.card_fin,show k028388366v8x2Pkeep.card=3 by decide,show k028388366v8x2Qkeep.card=6 by decide]; omega

noncomputable def item028388366v8x2 : Entry := ⟨"c16-028388366",PortBatch.entry028388366.tree,8,2,fun r s => by exact @pair028388366v8x2 r s⟩

def g34 : Edges 5 := [(0,1), (2,0), (3,0), (4,0)]

theorem boundg34 : Universal (edge g34) 7 :=
  LeafCertificates.relabel g34 PortPilot.g3 ([0, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

private def k028388367v8x2Pmap : Fin 16 → Option (Fin 10 ⊕ Fin 5) := ([some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inl 8), some (.inl 9)]).get
private def k028388367v8x2Pcut : Cut (edge PortBatch.entry028388367.tree) 8 false (ForestBudget.Split (edge g29) (edge g34)) :=
  ⟨⟨k028388367v8x2Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k028388367v8x2Pkeep : Finset (Fin 16) := {8,0,9}
private theorem k028388367v8x2Psafe : ∀ i∈k028388367v8x2Pkeep,i=8 ∨ orient (edge PortBatch.entry028388367.tree) (!false) 8 i := by unfold orient; decide

private theorem k028388367v8x2Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry028388367.tree) 8 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g29) (edge g34)) 17 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg29) (by exact @boundg34) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k028388367v8x2Pcut (by exact @PortBatch.case028388367) (by exact @forest) k028388367v8x2Pkeep k028388367v8x2Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k028388367v8x2Pkeep.card=3 by decide]; omega

private theorem k028388367v8x2Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g29) (edge g34)) (.inl 2) true s) (max (15+2*s) (17+s)) := by
  let cut := LeafCertificates.cut g29 2 true g31 (by decide)
  let keep : Finset (Fin 10) := {2,1,3,4,5,6}
  have safe : ∀ i∈keep,i=2 ∨ orient (edge g29) (!true) 2 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g34) cut keep safe (by exact @boundg29) (by exact @boundg31) (by exact @boundg34) s R ht
  rw [Fintype.card_fin,show keep.card=6 by decide]; exact room

def g35 : Edges 11 := [(0,9), (1,0), (2,1), (3,0), (3,4), (4,5), (6,4), (7,4), (8,4), (10,0)]

def g36 : Edges 10 := [(0,8), (1,0), (2,1), (3,4), (5,3), (6,3), (7,3), (9,0)]

theorem boundg35 : Universal (edge g35) 17 :=
  LeafCertificates.relabel g35 PortBatch.g524 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg524) (by decide)

theorem boundg36 : Universal (edge g36) 10 :=
  LeafCertificates.relabel g36 PortBatch.g526 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg526) (by decide)

private def k028388367v8x2Qmap : Fin 16 → Option (Fin 11 ⊕ Fin 4) := ([some (.inl 0), some (.inl 1), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inl 8), some (.inl 9), some (.inl 10)]).get
private def k028388367v8x2Qcut : Cut (edge PortBatch.entry028388367.tree) 2 true (ForestBudget.Split (edge g35) (edge g1)) :=
  ⟨⟨k028388367v8x2Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k028388367v8x2Qkeep : Finset (Fin 16) := {2,1,3,4,5,6}
private theorem k028388367v8x2Qsafe : ∀ i∈k028388367v8x2Qkeep,i=2 ∨ orient (edge PortBatch.entry028388367.tree) (!true) 2 i := by unfold orient; decide

private theorem k028388367v8x2Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry028388367.tree) 2 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g35) (edge g1)) 17 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg35) (by exact @boundg1) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k028388367v8x2Qcut (by exact @PortBatch.case028388367) (by exact @forest) k028388367v8x2Qkeep k028388367v8x2Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k028388367v8x2Qkeep.card=6 by decide]; omega

private theorem k028388367v8x2Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g35) (edge g1)) (.inl 3) false s) (max (17+2*s) (18+s)) := by
  let cut := LeafCertificates.cut g35 3 false g36 (by decide)
  let keep : Finset (Fin 11) := {3,0,4}
  have safe : ∀ i∈keep,i=3 ∨ orient (edge g35) (!false) 3 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g1) cut keep safe (by exact @boundg35) (by exact @boundg36) (by exact @boundg1) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair028388367v8x2 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry028388367.tree) 8 false r) (.inl 2) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k028388367v8x2Pcut k028388367v8x2Qcut (.inl 2) (.inl 3) rfl rfl k028388367v8x2Pkeep k028388367v8x2Qkeep k028388367v8x2Psafe k028388367v8x2Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (15+2*s) (17+s)) (max (17+2*r) (18+r))
    (by exact @k028388367v8x2Paxis r) (by exact @k028388367v8x2Qaxis s) (by exact @k028388367v8x2Pforest s) (by exact @k028388367v8x2Qforest r) _ R ht room
  rw [Fintype.card_fin,show k028388367v8x2Pkeep.card=3 by decide,show k028388367v8x2Qkeep.card=6 by decide]; omega

noncomputable def item028388367v8x2 : Entry := ⟨"c16-028388367",PortBatch.entry028388367.tree,8,2,fun r s => by exact @pair028388367v8x2 r s⟩

def g37 : Edges 9 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8)]

def g38 : Edges 6 := [(1,0), (1,2), (1,3), (1,4)]

def g39 : Edges 8 := [(0,1), (2,1), (3,1), (4,1), (6,5), (6,7)]

theorem boundg37 : Universal (edge g37) 16 :=
  LeafCertificates.relabel g37 PortBatch.g617 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg617) (by decide)

theorem boundg38 : Universal (edge g38) 8 :=
  LeafCertificates.relabel g38 PortBatch.g618 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg618) (by decide)

theorem boundg39 : Universal (edge g39) 9 :=
  LeafCertificates.relabel g39 PortBatch.g614 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg614) (by decide)

private def k215010824v0x1Pmap : Fin 16 → Option (Fin 9 ⊕ Fin 6) := ([none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inl 8), some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5)]).get
private def k215010824v0x1Pcut : Cut (edge PortBatch.entry215010824.tree) 0 false (ForestBudget.Split (edge g37) (edge g38)) :=
  ⟨⟨k215010824v0x1Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k215010824v0x1Pkeep : Finset (Fin 16) := {0,1,10,15}
private theorem k215010824v0x1Psafe : ∀ i∈k215010824v0x1Pkeep,i=0 ∨ orient (edge PortBatch.entry215010824.tree) (!false) 0 i := by unfold orient; decide

private theorem k215010824v0x1Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry215010824.tree) 0 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g37) (edge g38)) 17 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg37) (by exact @boundg38) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k215010824v0x1Pcut (by exact @PortBatch.case215010824) (by exact @forest) k215010824v0x1Pkeep k215010824v0x1Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k215010824v0x1Pkeep.card=4 by decide]; omega

private theorem k215010824v0x1Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g37) (edge g38)) (.inl 0) true s) (max (16+2*s) (17+s)) := by
  let cut := LeafCertificates.cut g37 0 true g39 (by decide)
  let keep : Finset (Fin 9) := {0,1,6}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g37) (!true) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g38) cut keep safe (by exact @boundg37) (by exact @boundg39) (by exact @boundg38) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

def g40 : Edges 7 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5)]

theorem boundg40 : Universal (edge g40) 12 :=
  LeafCertificates.relabel g40 PortBatch.g613 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg613) (by decide)

private def k215010824v0x1Qmap : Fin 16 → Option (Fin 7 ⊕ Fin 8) := ([some (.inl 0), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inr 7), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6)]).get
private def k215010824v0x1Qcut : Cut (edge PortBatch.entry215010824.tree) 1 true (ForestBudget.Split (edge g40) (edge g39)) :=
  ⟨⟨k215010824v0x1Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k215010824v0x1Qkeep : Finset (Fin 16) := {1,0,2,7}
private theorem k215010824v0x1Qsafe : ∀ i∈k215010824v0x1Qkeep,i=1 ∨ orient (edge PortBatch.entry215010824.tree) (!true) 1 i := by unfold orient; decide

private theorem k215010824v0x1Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry215010824.tree) 1 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g40) (edge g39)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg40) (by exact @boundg39) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k215010824v0x1Qcut (by exact @PortBatch.case215010824) (by exact @forest) k215010824v0x1Qkeep k215010824v0x1Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k215010824v0x1Qkeep.card=4 by decide]; omega

private theorem k215010824v0x1Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g40) (edge g39)) (.inl 0) false s) (max (12+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g40 0 false g38 (by decide)
  let keep : Finset (Fin 7) := {0,1,6}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g40) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g39) cut keep safe (by exact @boundg40) (by exact @boundg38) (by exact @boundg39) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair215010824v0x1 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry215010824.tree) 0 false r) (.inl 1) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k215010824v0x1Pcut k215010824v0x1Qcut (.inl 0) (.inl 0) rfl rfl k215010824v0x1Pkeep k215010824v0x1Qkeep k215010824v0x1Psafe k215010824v0x1Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (16+2*s) (17+s)) (max (12+2*r) (16+r))
    (by exact @k215010824v0x1Paxis r) (by exact @k215010824v0x1Qaxis s) (by exact @k215010824v0x1Pforest s) (by exact @k215010824v0x1Qforest r) _ R ht room
  rw [Fintype.card_fin,show k215010824v0x1Pkeep.card=4 by decide,show k215010824v0x1Qkeep.card=4 by decide]; omega

noncomputable def item215010824v0x1 : Entry := ⟨"c16-215010824",PortBatch.entry215010824.tree,0,1,fun r s => by exact @pair215010824v0x1 r s⟩

def g41 : Edges 8 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (5,7)]

def g42 : Edges 7 := [(1,0), (2,0), (3,0), (5,4), (6,4)]

def g43 : Edges 7 := [(0,1), (2,1), (3,1), (4,5), (4,6)]

theorem boundg41 : Universal (edge g41) 14 :=
  LeafCertificates.relabel g41 PortBatch.g654 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg654) (by decide)

theorem boundg42 : Universal (edge g42) 8 :=
  LeafCertificates.relabel g42 g18 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg18) (by decide)

theorem boundg43 : Universal (edge g43) 8 :=
  LeafCertificates.relabel g43 g25 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg25) (by decide)

private def k224619413v1x0Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7)]).get
private def k224619413v1x0Pcut : Cut (edge PortBatch.entry224619413.tree) 1 false (ForestBudget.Split (edge g41) (edge g42)) :=
  ⟨⟨k224619413v1x0Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k224619413v1x0Pkeep : Finset (Fin 16) := {1,0,2,6}
private theorem k224619413v1x0Psafe : ∀ i∈k224619413v1x0Pkeep,i=1 ∨ orient (edge PortBatch.entry224619413.tree) (!false) 1 i := by unfold orient; decide

private theorem k224619413v1x0Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry224619413.tree) 1 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g41) (edge g42)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg41) (by exact @boundg42) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k224619413v1x0Pcut (by exact @PortBatch.case224619413) (by exact @forest) k224619413v1x0Pkeep k224619413v1x0Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k224619413v1x0Pkeep.card=4 by decide]; omega

private theorem k224619413v1x0Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g41) (edge g42)) (.inl 0) true s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g41 0 true g43 (by decide)
  let keep : Finset (Fin 8) := {0,1,5}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g41) (!true) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g42) cut keep safe (by exact @boundg41) (by exact @boundg43) (by exact @boundg42) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

def g44 : Edges 8 := [(0,1), (0,5), (2,1), (3,1), (4,1), (6,5), (7,5)]

theorem boundg44 : Universal (edge g44) 14 :=
  LeafCertificates.relabel g44 PortBatch.g634 ([2, 3, 4, 5, 6, 1, 0, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg634) (by decide)

private def k224619413v1x0Qmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6)]).get
private def k224619413v1x0Qcut : Cut (edge PortBatch.entry224619413.tree) 0 true (ForestBudget.Split (edge g44) (edge g43)) :=
  ⟨⟨k224619413v1x0Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k224619413v1x0Qkeep : Finset (Fin 16) := {0,1,9,13}
private theorem k224619413v1x0Qsafe : ∀ i∈k224619413v1x0Qkeep,i=0 ∨ orient (edge PortBatch.entry224619413.tree) (!true) 0 i := by unfold orient; decide

private theorem k224619413v1x0Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry224619413.tree) 0 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g44) (edge g43)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg44) (by exact @boundg43) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k224619413v1x0Qcut (by exact @PortBatch.case224619413) (by exact @forest) k224619413v1x0Qkeep k224619413v1x0Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k224619413v1x0Qkeep.card=4 by decide]; omega

private theorem k224619413v1x0Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g44) (edge g43)) (.inl 0) false s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g44 0 false g42 (by decide)
  let keep : Finset (Fin 8) := {0,1,5}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g44) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g43) cut keep safe (by exact @boundg44) (by exact @boundg42) (by exact @boundg43) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair224619413v1x0 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry224619413.tree) 1 false r) (.inl 0) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k224619413v1x0Pcut k224619413v1x0Qcut (.inl 0) (.inl 0) rfl rfl k224619413v1x0Pkeep k224619413v1x0Qkeep k224619413v1x0Psafe k224619413v1x0Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (14+2*s) (16+s)) (max (14+2*r) (16+r))
    (by exact @k224619413v1x0Paxis r) (by exact @k224619413v1x0Qaxis s) (by exact @k224619413v1x0Pforest s) (by exact @k224619413v1x0Qforest r) _ R ht room
  rw [Fintype.card_fin,show k224619413v1x0Pkeep.card=4 by decide,show k224619413v1x0Qkeep.card=4 by decide]; omega

noncomputable def item224619413v1x0 : Entry := ⟨"c16-224619413",PortBatch.entry224619413.tree,1,0,fun r s => by exact @pair224619413v1x0 r s⟩

def g45 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (5,7)]

def g46 : Edges 7 := [(1,0), (1,2), (1,3), (4,5), (4,6)]

theorem boundg45 : Universal (edge g45) 12 :=
  LeafCertificates.relabel g45 PortBatch.g661 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg661) (by decide)

theorem boundg46 : Universal (edge g46) 8 :=
  LeafCertificates.relabel g46 g42 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg42) (by decide)

private def k224619416v1x0Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7)]).get
private def k224619416v1x0Pcut : Cut (edge PortBatch.entry224619416.tree) 1 false (ForestBudget.Split (edge g45) (edge g42)) :=
  ⟨⟨k224619416v1x0Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k224619416v1x0Pkeep : Finset (Fin 16) := {1,0,2,6}
private theorem k224619416v1x0Psafe : ∀ i∈k224619416v1x0Pkeep,i=1 ∨ orient (edge PortBatch.entry224619416.tree) (!false) 1 i := by unfold orient; decide

private theorem k224619416v1x0Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry224619416.tree) 1 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g45) (edge g42)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg45) (by exact @boundg42) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k224619416v1x0Pcut (by exact @PortBatch.case224619416) (by exact @forest) k224619416v1x0Pkeep k224619416v1x0Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k224619416v1x0Pkeep.card=4 by decide]; omega

private theorem k224619416v1x0Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g45) (edge g42)) (.inl 0) true s) (max (12+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g45 0 true g46 (by decide)
  let keep : Finset (Fin 8) := {0,1,5}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g45) (!true) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g42) cut keep safe (by exact @boundg45) (by exact @boundg46) (by exact @boundg42) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

private def k224619416v1x0Qmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6)]).get
private def k224619416v1x0Qcut : Cut (edge PortBatch.entry224619416.tree) 0 true (ForestBudget.Split (edge g44) (edge g46)) :=
  ⟨⟨k224619416v1x0Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k224619416v1x0Qkeep : Finset (Fin 16) := {0,1,9,13}
private theorem k224619416v1x0Qsafe : ∀ i∈k224619416v1x0Qkeep,i=0 ∨ orient (edge PortBatch.entry224619416.tree) (!true) 0 i := by unfold orient; decide

private theorem k224619416v1x0Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry224619416.tree) 0 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g44) (edge g46)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg44) (by exact @boundg46) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k224619416v1x0Qcut (by exact @PortBatch.case224619416) (by exact @forest) k224619416v1x0Qkeep k224619416v1x0Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k224619416v1x0Qkeep.card=4 by decide]; omega

private theorem k224619416v1x0Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g44) (edge g46)) (.inl 0) false s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g44 0 false g42 (by decide)
  let keep : Finset (Fin 8) := {0,1,5}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g44) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g46) cut keep safe (by exact @boundg44) (by exact @boundg42) (by exact @boundg46) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair224619416v1x0 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry224619416.tree) 1 false r) (.inl 0) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k224619416v1x0Pcut k224619416v1x0Qcut (.inl 0) (.inl 0) rfl rfl k224619416v1x0Pkeep k224619416v1x0Qkeep k224619416v1x0Psafe k224619416v1x0Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (12+2*s) (16+s)) (max (14+2*r) (16+r))
    (by exact @k224619416v1x0Paxis r) (by exact @k224619416v1x0Qaxis s) (by exact @k224619416v1x0Pforest s) (by exact @k224619416v1x0Qforest r) _ R ht room
  rw [Fintype.card_fin,show k224619416v1x0Pkeep.card=4 by decide,show k224619416v1x0Qkeep.card=4 by decide]; omega

noncomputable def item224619416v1x0 : Entry := ⟨"c16-224619416",PortBatch.entry224619416.tree,1,0,fun r s => by exact @pair224619416v1x0 r s⟩

def g47 : Edges 8 := [(1,0), (1,2), (3,2), (4,0), (4,5), (4,6), (4,7)]

def g48 : Edges 7 := [(0,1), (2,1), (3,4), (3,5), (3,6)]

theorem boundg47 : Universal (edge g47) 14 :=
  LeafCertificates.relabel g47 PortBatch.g668 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg668) (by decide)

theorem boundg48 : Universal (edge g48) 8 :=
  LeafCertificates.relabel g48 g43 ([5, 4, 6, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg43) (by decide)

private def k224681309v1x0Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7)]).get
private def k224681309v1x0Pcut : Cut (edge PortBatch.entry224681309.tree) 1 false (ForestBudget.Split (edge g47) (edge g42)) :=
  ⟨⟨k224681309v1x0Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k224681309v1x0Pkeep : Finset (Fin 16) := {1,0,2,6}
private theorem k224681309v1x0Psafe : ∀ i∈k224681309v1x0Pkeep,i=1 ∨ orient (edge PortBatch.entry224681309.tree) (!false) 1 i := by unfold orient; decide

private theorem k224681309v1x0Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry224681309.tree) 1 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g47) (edge g42)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg47) (by exact @boundg42) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k224681309v1x0Pcut (by exact @PortBatch.case224681309) (by exact @forest) k224681309v1x0Pkeep k224681309v1x0Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k224681309v1x0Pkeep.card=4 by decide]; omega

private theorem k224681309v1x0Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g47) (edge g42)) (.inl 0) true s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g47 0 true g48 (by decide)
  let keep : Finset (Fin 8) := {0,1,4}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g47) (!true) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g42) cut keep safe (by exact @boundg47) (by exact @boundg48) (by exact @boundg42) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

private def k224681309v1x0Qmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6)]).get
private def k224681309v1x0Qcut : Cut (edge PortBatch.entry224681309.tree) 0 true (ForestBudget.Split (edge g44) (edge g48)) :=
  ⟨⟨k224681309v1x0Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k224681309v1x0Qkeep : Finset (Fin 16) := {0,1,9,12}
private theorem k224681309v1x0Qsafe : ∀ i∈k224681309v1x0Qkeep,i=0 ∨ orient (edge PortBatch.entry224681309.tree) (!true) 0 i := by unfold orient; decide

private theorem k224681309v1x0Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry224681309.tree) 0 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g44) (edge g48)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg44) (by exact @boundg48) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k224681309v1x0Qcut (by exact @PortBatch.case224681309) (by exact @forest) k224681309v1x0Qkeep k224681309v1x0Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k224681309v1x0Qkeep.card=4 by decide]; omega

private theorem k224681309v1x0Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g44) (edge g48)) (.inl 0) false s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g44 0 false g42 (by decide)
  let keep : Finset (Fin 8) := {0,1,5}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g44) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g48) cut keep safe (by exact @boundg44) (by exact @boundg42) (by exact @boundg48) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair224681309v1x0 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry224681309.tree) 1 false r) (.inl 0) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k224681309v1x0Pcut k224681309v1x0Qcut (.inl 0) (.inl 0) rfl rfl k224681309v1x0Pkeep k224681309v1x0Qkeep k224681309v1x0Psafe k224681309v1x0Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (14+2*s) (16+s)) (max (14+2*r) (16+r))
    (by exact @k224681309v1x0Paxis r) (by exact @k224681309v1x0Qaxis s) (by exact @k224681309v1x0Pforest s) (by exact @k224681309v1x0Qforest r) _ R ht room
  rw [Fintype.card_fin,show k224681309v1x0Pkeep.card=4 by decide,show k224681309v1x0Qkeep.card=4 by decide]; omega

noncomputable def item224681309v1x0 : Entry := ⟨"c16-224681309",PortBatch.entry224681309.tree,1,0,fun r s => by exact @pair224681309v1x0 r s⟩

def g49 : Edges 8 := [(1,0), (2,1), (2,3), (4,0), (4,5), (4,6), (4,7)]

def g50 : Edges 7 := [(1,0), (1,2), (3,4), (3,5), (3,6)]

theorem boundg49 : Universal (edge g49) 14 :=
  LeafCertificates.relabel g49 PortBatch.g674 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg674) (by decide)

theorem boundg50 : Universal (edge g50) 8 :=
  LeafCertificates.relabel g50 g46 ([5, 4, 6, 1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg46) (by decide)

private def k224681313v1x0Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7)]).get
private def k224681313v1x0Pcut : Cut (edge PortBatch.entry224681313.tree) 1 false (ForestBudget.Split (edge g49) (edge g42)) :=
  ⟨⟨k224681313v1x0Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k224681313v1x0Pkeep : Finset (Fin 16) := {1,0,2,6}
private theorem k224681313v1x0Psafe : ∀ i∈k224681313v1x0Pkeep,i=1 ∨ orient (edge PortBatch.entry224681313.tree) (!false) 1 i := by unfold orient; decide

private theorem k224681313v1x0Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry224681313.tree) 1 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g49) (edge g42)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg49) (by exact @boundg42) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k224681313v1x0Pcut (by exact @PortBatch.case224681313) (by exact @forest) k224681313v1x0Pkeep k224681313v1x0Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k224681313v1x0Pkeep.card=4 by decide]; omega

private theorem k224681313v1x0Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g49) (edge g42)) (.inl 0) true s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g49 0 true g50 (by decide)
  let keep : Finset (Fin 8) := {0,1,4}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g49) (!true) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g42) cut keep safe (by exact @boundg49) (by exact @boundg50) (by exact @boundg42) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

private def k224681313v1x0Qmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6)]).get
private def k224681313v1x0Qcut : Cut (edge PortBatch.entry224681313.tree) 0 true (ForestBudget.Split (edge g44) (edge g50)) :=
  ⟨⟨k224681313v1x0Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k224681313v1x0Qkeep : Finset (Fin 16) := {0,1,9,12}
private theorem k224681313v1x0Qsafe : ∀ i∈k224681313v1x0Qkeep,i=0 ∨ orient (edge PortBatch.entry224681313.tree) (!true) 0 i := by unfold orient; decide

private theorem k224681313v1x0Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry224681313.tree) 0 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g44) (edge g50)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg44) (by exact @boundg50) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k224681313v1x0Qcut (by exact @PortBatch.case224681313) (by exact @forest) k224681313v1x0Qkeep k224681313v1x0Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k224681313v1x0Qkeep.card=4 by decide]; omega

private theorem k224681313v1x0Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g44) (edge g50)) (.inl 0) false s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g44 0 false g42 (by decide)
  let keep : Finset (Fin 8) := {0,1,5}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g44) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g50) cut keep safe (by exact @boundg44) (by exact @boundg42) (by exact @boundg50) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair224681313v1x0 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry224681313.tree) 1 false r) (.inl 0) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k224681313v1x0Pcut k224681313v1x0Qcut (.inl 0) (.inl 0) rfl rfl k224681313v1x0Pkeep k224681313v1x0Qkeep k224681313v1x0Psafe k224681313v1x0Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (14+2*s) (16+s)) (max (14+2*r) (16+r))
    (by exact @k224681313v1x0Paxis r) (by exact @k224681313v1x0Qaxis s) (by exact @k224681313v1x0Pforest s) (by exact @k224681313v1x0Qforest r) _ R ht room
  rw [Fintype.card_fin,show k224681313v1x0Pkeep.card=4 by decide,show k224681313v1x0Qkeep.card=4 by decide]; omega

noncomputable def item224681313v1x0 : Entry := ⟨"c16-224681313",PortBatch.entry224681313.tree,1,0,fun r s => by exact @pair224681313v1x0 r s⟩

def g51 : Edges 8 := [(0,1), (0,2), (3,2), (3,4), (3,5), (3,6), (7,2)]

def g52 : Edges 7 := [(0,1), (2,3), (2,4), (2,5)]

theorem boundg51 : Universal (edge g51) 14 :=
  LeafCertificates.relabel g51 g17 ([1, 0, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg17) (by decide)

theorem boundg52 : Universal (edge g52) 7 :=
  LeafCertificates.relabel g52 g19 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg19) (by decide)

private def k314128340v2x10Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), some (.inl 1), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7)]).get
private def k314128340v2x10Pcut : Cut (edge PortBatch.entry314128340.tree) 2 false (ForestBudget.Split (edge g51) (edge g42)) :=
  ⟨⟨k314128340v2x10Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k314128340v2x10Pkeep : Finset (Fin 16) := {2,1,3,7}
private theorem k314128340v2x10Psafe : ∀ i∈k314128340v2x10Pkeep,i=2 ∨ orient (edge PortBatch.entry314128340.tree) (!false) 2 i := by unfold orient; decide

private theorem k314128340v2x10Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry314128340.tree) 2 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g51) (edge g42)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg51) (by exact @boundg42) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k314128340v2x10Pcut (by exact @PortBatch.case314128340) (by exact @forest) k314128340v2x10Pkeep k314128340v2x10Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k314128340v2x10Pkeep.card=4 by decide]; omega

private theorem k314128340v2x10Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g51) (edge g42)) (.inl 2) true s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g51 2 true g52 (by decide)
  let keep : Finset (Fin 8) := {2,0,3,7}
  have safe : ∀ i∈keep,i=2 ∨ orient (edge g51) (!true) 2 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g42) cut keep safe (by exact @boundg51) (by exact @boundg52) (by exact @boundg42) s R ht
  rw [Fintype.card_fin,show keep.card=4 by decide]; exact room

def g53 : Edges 10 := [(0,1), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (8,7), (9,7)]

def g54 : Edges 9 := [(0,1), (3,2), (4,2), (5,2), (7,6), (8,6)]

theorem boundg54 : Universal (edge g54) 9 :=
  LeafCertificates.relabel g54 g22 ([1, 0, 3, 2, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg22) (by decide)

def g53p2 : Rule (edge g53) :=
  labelled_rule g53 g3 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg54) (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 18 :=
  by_window ([g53p2] : List (Rule (edge g53))).get 18 0 9 (by decide) (by decide)

private def k314128340v2x10Qmap : Fin 16 → Option (Fin 10 ⊕ Fin 5) := ([some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inl 8), some (.inl 9), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4)]).get
private def k314128340v2x10Qcut : Cut (edge PortBatch.entry314128340.tree) 10 true (ForestBudget.Split (edge g53) (edge g21)) :=
  ⟨⟨k314128340v2x10Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k314128340v2x10Qkeep : Finset (Fin 16) := {10,0,11,15}
private theorem k314128340v2x10Qsafe : ∀ i∈k314128340v2x10Qkeep,i=10 ∨ orient (edge PortBatch.entry314128340.tree) (!true) 10 i := by unfold orient; decide

private theorem k314128340v2x10Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry314128340.tree) 10 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g53) (edge g21)) 18 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg53) (by exact @boundg21) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k314128340v2x10Qcut (by exact @PortBatch.case314128340) (by exact @forest) k314128340v2x10Qkeep k314128340v2x10Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k314128340v2x10Qkeep.card=4 by decide]; omega

private theorem k314128340v2x10Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g53) (edge g21)) (.inl 2) false s) (max (18+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g53 2 false g54 (by decide)
  let keep : Finset (Fin 10) := {2,1,3,7}
  have safe : ∀ i∈keep,i=2 ∨ orient (edge g53) (!false) 2 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g21) cut keep safe (by exact @boundg53) (by exact @boundg54) (by exact @boundg21) s R ht
  rw [Fintype.card_fin,show keep.card=4 by decide]; exact room

theorem pair314128340v2x10 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry314128340.tree) 2 false r) (.inl 10) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k314128340v2x10Pcut k314128340v2x10Qcut (.inl 2) (.inl 2) rfl rfl k314128340v2x10Pkeep k314128340v2x10Qkeep k314128340v2x10Psafe k314128340v2x10Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (14+2*s) (16+s)) (max (18+2*r) (16+r))
    (by exact @k314128340v2x10Paxis r) (by exact @k314128340v2x10Qaxis s) (by exact @k314128340v2x10Pforest s) (by exact @k314128340v2x10Qforest r) _ R ht room
  rw [Fintype.card_fin,show k314128340v2x10Pkeep.card=4 by decide,show k314128340v2x10Qkeep.card=4 by decide]; omega

noncomputable def item314128340v2x10 : Entry := ⟨"c16-314128340",PortBatch.entry314128340.tree,2,10,fun r s => by exact @pair314128340v2x10 r s⟩

private def k320019001v0x1Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6)]).get
private def k320019001v0x1Pcut : Cut (edge PortBatch.entry320019001.tree) 0 false (ForestBudget.Split (edge g41) (edge g25)) :=
  ⟨⟨k320019001v0x1Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k320019001v0x1Pkeep : Finset (Fin 16) := {0,1,9,13}
private theorem k320019001v0x1Psafe : ∀ i∈k320019001v0x1Pkeep,i=0 ∨ orient (edge PortBatch.entry320019001.tree) (!false) 0 i := by unfold orient; decide

private theorem k320019001v0x1Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry320019001.tree) 0 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g41) (edge g25)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg41) (by exact @boundg25) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k320019001v0x1Pcut (by exact @PortBatch.case320019001) (by exact @forest) k320019001v0x1Pkeep k320019001v0x1Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k320019001v0x1Pkeep.card=4 by decide]; omega

private theorem k320019001v0x1Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g41) (edge g25)) (.inl 0) true s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g41 0 true g43 (by decide)
  let keep : Finset (Fin 8) := {0,1,5}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g41) (!true) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g25) cut keep safe (by exact @boundg41) (by exact @boundg43) (by exact @boundg25) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

def g55 : Edges 8 := [(0,1), (0,5), (2,1), (2,3), (2,4), (6,5), (7,5)]

theorem boundg55 : Universal (edge g55) 14 :=
  LeafCertificates.relabel g55 g41 ([1, 0, 5, 6, 7, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg41) (by decide)

private def k320019001v0x1Qmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7)]).get
private def k320019001v0x1Qcut : Cut (edge PortBatch.entry320019001.tree) 1 true (ForestBudget.Split (edge g55) (edge g43)) :=
  ⟨⟨k320019001v0x1Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k320019001v0x1Qkeep : Finset (Fin 16) := {1,0,2,6}
private theorem k320019001v0x1Qsafe : ∀ i∈k320019001v0x1Qkeep,i=1 ∨ orient (edge PortBatch.entry320019001.tree) (!true) 1 i := by unfold orient; decide

private theorem k320019001v0x1Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry320019001.tree) 1 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g55) (edge g43)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg55) (by exact @boundg43) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k320019001v0x1Qcut (by exact @PortBatch.case320019001) (by exact @forest) k320019001v0x1Qkeep k320019001v0x1Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k320019001v0x1Qkeep.card=4 by decide]; omega

private theorem k320019001v0x1Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g55) (edge g43)) (.inl 0) false s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g55 0 false g25 (by decide)
  let keep : Finset (Fin 8) := {0,1,5}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g55) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g43) cut keep safe (by exact @boundg55) (by exact @boundg25) (by exact @boundg43) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair320019001v0x1 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry320019001.tree) 0 false r) (.inl 1) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k320019001v0x1Pcut k320019001v0x1Qcut (.inl 0) (.inl 0) rfl rfl k320019001v0x1Pkeep k320019001v0x1Qkeep k320019001v0x1Psafe k320019001v0x1Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (14+2*s) (16+s)) (max (14+2*r) (16+r))
    (by exact @k320019001v0x1Paxis r) (by exact @k320019001v0x1Qaxis s) (by exact @k320019001v0x1Pforest s) (by exact @k320019001v0x1Qforest r) _ R ht room
  rw [Fintype.card_fin,show k320019001v0x1Pkeep.card=4 by decide,show k320019001v0x1Qkeep.card=4 by decide]; omega

noncomputable def item320019001v0x1 : Entry := ⟨"c16-320019001",PortBatch.entry320019001.tree,0,1,fun r s => by exact @pair320019001v0x1 r s⟩

private def k320019028v0x1Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6)]).get
private def k320019028v0x1Pcut : Cut (edge PortBatch.entry320019028.tree) 0 false (ForestBudget.Split (edge g45) (edge g18)) :=
  ⟨⟨k320019028v0x1Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k320019028v0x1Pkeep : Finset (Fin 16) := {0,1,9,13}
private theorem k320019028v0x1Psafe : ∀ i∈k320019028v0x1Pkeep,i=0 ∨ orient (edge PortBatch.entry320019028.tree) (!false) 0 i := by unfold orient; decide

private theorem k320019028v0x1Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry320019028.tree) 0 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g45) (edge g18)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg45) (by exact @boundg18) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k320019028v0x1Pcut (by exact @PortBatch.case320019028) (by exact @forest) k320019028v0x1Pkeep k320019028v0x1Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k320019028v0x1Pkeep.card=4 by decide]; omega

private theorem k320019028v0x1Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g45) (edge g18)) (.inl 0) true s) (max (12+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g45 0 true g46 (by decide)
  let keep : Finset (Fin 8) := {0,1,5}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g45) (!true) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g18) cut keep safe (by exact @boundg45) (by exact @boundg46) (by exact @boundg18) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

def g56 : Edges 8 := [(0,1), (0,5), (1,2), (3,2), (4,2), (6,5), (7,5)]

theorem boundg56 : Universal (edge g56) 12 :=
  LeafCertificates.relabel g56 g45 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg45) (by decide)

private def k320019028v0x1Qmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7)]).get
private def k320019028v0x1Qcut : Cut (edge PortBatch.entry320019028.tree) 1 true (ForestBudget.Split (edge g56) (edge g46)) :=
  ⟨⟨k320019028v0x1Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k320019028v0x1Qkeep : Finset (Fin 16) := {1,0,2,6}
private theorem k320019028v0x1Qsafe : ∀ i∈k320019028v0x1Qkeep,i=1 ∨ orient (edge PortBatch.entry320019028.tree) (!true) 1 i := by unfold orient; decide

private theorem k320019028v0x1Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry320019028.tree) 1 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g56) (edge g46)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg56) (by exact @boundg46) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k320019028v0x1Qcut (by exact @PortBatch.case320019028) (by exact @forest) k320019028v0x1Qkeep k320019028v0x1Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k320019028v0x1Qkeep.card=4 by decide]; omega

private theorem k320019028v0x1Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g56) (edge g46)) (.inl 0) false s) (max (12+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g56 0 false g18 (by decide)
  let keep : Finset (Fin 8) := {0,1,5}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g56) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g46) cut keep safe (by exact @boundg56) (by exact @boundg18) (by exact @boundg46) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair320019028v0x1 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry320019028.tree) 0 false r) (.inl 1) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k320019028v0x1Pcut k320019028v0x1Qcut (.inl 0) (.inl 0) rfl rfl k320019028v0x1Pkeep k320019028v0x1Qkeep k320019028v0x1Psafe k320019028v0x1Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (12+2*s) (16+s)) (max (12+2*r) (16+r))
    (by exact @k320019028v0x1Paxis r) (by exact @k320019028v0x1Qaxis s) (by exact @k320019028v0x1Pforest s) (by exact @k320019028v0x1Qforest r) _ R ht room
  rw [Fintype.card_fin,show k320019028v0x1Pkeep.card=4 by decide,show k320019028v0x1Qkeep.card=4 by decide]; omega

noncomputable def item320019028v0x1 : Entry := ⟨"c16-320019028",PortBatch.entry320019028.tree,0,1,fun r s => by exact @pair320019028v0x1 r s⟩

private def k320019029v0x1Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6)]).get
private def k320019029v0x1Pcut : Cut (edge PortBatch.entry320019029.tree) 0 false (ForestBudget.Split (edge g45) (edge g25)) :=
  ⟨⟨k320019029v0x1Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k320019029v0x1Pkeep : Finset (Fin 16) := {0,1,9,13}
private theorem k320019029v0x1Psafe : ∀ i∈k320019029v0x1Pkeep,i=0 ∨ orient (edge PortBatch.entry320019029.tree) (!false) 0 i := by unfold orient; decide

private theorem k320019029v0x1Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry320019029.tree) 0 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g45) (edge g25)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg45) (by exact @boundg25) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k320019029v0x1Pcut (by exact @PortBatch.case320019029) (by exact @forest) k320019029v0x1Pkeep k320019029v0x1Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k320019029v0x1Pkeep.card=4 by decide]; omega

private theorem k320019029v0x1Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g45) (edge g25)) (.inl 0) true s) (max (12+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g45 0 true g46 (by decide)
  let keep : Finset (Fin 8) := {0,1,5}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g45) (!true) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g25) cut keep safe (by exact @boundg45) (by exact @boundg46) (by exact @boundg25) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

private def k320019029v0x1Qmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7)]).get
private def k320019029v0x1Qcut : Cut (edge PortBatch.entry320019029.tree) 1 true (ForestBudget.Split (edge g55) (edge g46)) :=
  ⟨⟨k320019029v0x1Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k320019029v0x1Qkeep : Finset (Fin 16) := {1,0,2,6}
private theorem k320019029v0x1Qsafe : ∀ i∈k320019029v0x1Qkeep,i=1 ∨ orient (edge PortBatch.entry320019029.tree) (!true) 1 i := by unfold orient; decide

private theorem k320019029v0x1Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry320019029.tree) 1 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g55) (edge g46)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg55) (by exact @boundg46) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k320019029v0x1Qcut (by exact @PortBatch.case320019029) (by exact @forest) k320019029v0x1Qkeep k320019029v0x1Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k320019029v0x1Qkeep.card=4 by decide]; omega

private theorem k320019029v0x1Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g55) (edge g46)) (.inl 0) false s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g55 0 false g25 (by decide)
  let keep : Finset (Fin 8) := {0,1,5}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g55) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g46) cut keep safe (by exact @boundg55) (by exact @boundg25) (by exact @boundg46) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair320019029v0x1 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry320019029.tree) 0 false r) (.inl 1) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k320019029v0x1Pcut k320019029v0x1Qcut (.inl 0) (.inl 0) rfl rfl k320019029v0x1Pkeep k320019029v0x1Qkeep k320019029v0x1Psafe k320019029v0x1Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (12+2*s) (16+s)) (max (14+2*r) (16+r))
    (by exact @k320019029v0x1Paxis r) (by exact @k320019029v0x1Qaxis s) (by exact @k320019029v0x1Pforest s) (by exact @k320019029v0x1Qforest r) _ R ht room
  rw [Fintype.card_fin,show k320019029v0x1Pkeep.card=4 by decide,show k320019029v0x1Qkeep.card=4 by decide]; omega

noncomputable def item320019029v0x1 : Entry := ⟨"c16-320019029",PortBatch.entry320019029.tree,0,1,fun r s => by exact @pair320019029v0x1 r s⟩

private def k320113264v1x0Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7)]).get
private def k320113264v1x0Pcut : Cut (edge PortBatch.entry320113264.tree) 1 false (ForestBudget.Split (edge g47) (edge g18)) :=
  ⟨⟨k320113264v1x0Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k320113264v1x0Pkeep : Finset (Fin 16) := {1,0,2,6}
private theorem k320113264v1x0Psafe : ∀ i∈k320113264v1x0Pkeep,i=1 ∨ orient (edge PortBatch.entry320113264.tree) (!false) 1 i := by unfold orient; decide

private theorem k320113264v1x0Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry320113264.tree) 1 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g47) (edge g18)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg47) (by exact @boundg18) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k320113264v1x0Pcut (by exact @PortBatch.case320113264) (by exact @forest) k320113264v1x0Pkeep k320113264v1x0Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k320113264v1x0Pkeep.card=4 by decide]; omega

private theorem k320113264v1x0Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g47) (edge g18)) (.inl 0) true s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g47 0 true g48 (by decide)
  let keep : Finset (Fin 8) := {0,1,4}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g47) (!true) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g18) cut keep safe (by exact @boundg47) (by exact @boundg48) (by exact @boundg18) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

private def k320113264v1x0Qmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6)]).get
private def k320113264v1x0Qcut : Cut (edge PortBatch.entry320113264.tree) 0 true (ForestBudget.Split (edge g56) (edge g48)) :=
  ⟨⟨k320113264v1x0Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k320113264v1x0Qkeep : Finset (Fin 16) := {0,1,9,12}
private theorem k320113264v1x0Qsafe : ∀ i∈k320113264v1x0Qkeep,i=0 ∨ orient (edge PortBatch.entry320113264.tree) (!true) 0 i := by unfold orient; decide

private theorem k320113264v1x0Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry320113264.tree) 0 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g56) (edge g48)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg56) (by exact @boundg48) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k320113264v1x0Qcut (by exact @PortBatch.case320113264) (by exact @forest) k320113264v1x0Qkeep k320113264v1x0Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k320113264v1x0Qkeep.card=4 by decide]; omega

private theorem k320113264v1x0Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g56) (edge g48)) (.inl 0) false s) (max (12+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g56 0 false g18 (by decide)
  let keep : Finset (Fin 8) := {0,1,5}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g56) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g48) cut keep safe (by exact @boundg56) (by exact @boundg18) (by exact @boundg48) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair320113264v1x0 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry320113264.tree) 1 false r) (.inl 0) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k320113264v1x0Pcut k320113264v1x0Qcut (.inl 0) (.inl 0) rfl rfl k320113264v1x0Pkeep k320113264v1x0Qkeep k320113264v1x0Psafe k320113264v1x0Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (14+2*s) (16+s)) (max (12+2*r) (16+r))
    (by exact @k320113264v1x0Paxis r) (by exact @k320113264v1x0Qaxis s) (by exact @k320113264v1x0Pforest s) (by exact @k320113264v1x0Qforest r) _ R ht room
  rw [Fintype.card_fin,show k320113264v1x0Pkeep.card=4 by decide,show k320113264v1x0Qkeep.card=4 by decide]; omega

noncomputable def item320113264v1x0 : Entry := ⟨"c16-320113264",PortBatch.entry320113264.tree,1,0,fun r s => by exact @pair320113264v1x0 r s⟩

private def k320113268v1x0Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7)]).get
private def k320113268v1x0Pcut : Cut (edge PortBatch.entry320113268.tree) 1 false (ForestBudget.Split (edge g49) (edge g18)) :=
  ⟨⟨k320113268v1x0Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k320113268v1x0Pkeep : Finset (Fin 16) := {1,0,2,6}
private theorem k320113268v1x0Psafe : ∀ i∈k320113268v1x0Pkeep,i=1 ∨ orient (edge PortBatch.entry320113268.tree) (!false) 1 i := by unfold orient; decide

private theorem k320113268v1x0Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry320113268.tree) 1 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g49) (edge g18)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg49) (by exact @boundg18) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k320113268v1x0Pcut (by exact @PortBatch.case320113268) (by exact @forest) k320113268v1x0Pkeep k320113268v1x0Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k320113268v1x0Pkeep.card=4 by decide]; omega

private theorem k320113268v1x0Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g49) (edge g18)) (.inl 0) true s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g49 0 true g50 (by decide)
  let keep : Finset (Fin 8) := {0,1,4}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g49) (!true) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g18) cut keep safe (by exact @boundg49) (by exact @boundg50) (by exact @boundg18) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

private def k320113268v1x0Qmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6)]).get
private def k320113268v1x0Qcut : Cut (edge PortBatch.entry320113268.tree) 0 true (ForestBudget.Split (edge g56) (edge g50)) :=
  ⟨⟨k320113268v1x0Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k320113268v1x0Qkeep : Finset (Fin 16) := {0,1,9,12}
private theorem k320113268v1x0Qsafe : ∀ i∈k320113268v1x0Qkeep,i=0 ∨ orient (edge PortBatch.entry320113268.tree) (!true) 0 i := by unfold orient; decide

private theorem k320113268v1x0Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry320113268.tree) 0 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g56) (edge g50)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg56) (by exact @boundg50) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k320113268v1x0Qcut (by exact @PortBatch.case320113268) (by exact @forest) k320113268v1x0Qkeep k320113268v1x0Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k320113268v1x0Qkeep.card=4 by decide]; omega

private theorem k320113268v1x0Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g56) (edge g50)) (.inl 0) false s) (max (12+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g56 0 false g18 (by decide)
  let keep : Finset (Fin 8) := {0,1,5}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g56) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g50) cut keep safe (by exact @boundg56) (by exact @boundg18) (by exact @boundg50) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair320113268v1x0 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry320113268.tree) 1 false r) (.inl 0) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k320113268v1x0Pcut k320113268v1x0Qcut (.inl 0) (.inl 0) rfl rfl k320113268v1x0Pkeep k320113268v1x0Qkeep k320113268v1x0Psafe k320113268v1x0Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (14+2*s) (16+s)) (max (12+2*r) (16+r))
    (by exact @k320113268v1x0Paxis r) (by exact @k320113268v1x0Qaxis s) (by exact @k320113268v1x0Pforest s) (by exact @k320113268v1x0Qforest r) _ R ht room
  rw [Fintype.card_fin,show k320113268v1x0Pkeep.card=4 by decide,show k320113268v1x0Qkeep.card=4 by decide]; omega

noncomputable def item320113268v1x0 : Entry := ⟨"c16-320113268",PortBatch.entry320113268.tree,1,0,fun r s => by exact @pair320113268v1x0 r s⟩

private def k320113304v1x0Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7)]).get
private def k320113304v1x0Pcut : Cut (edge PortBatch.entry320113304.tree) 1 false (ForestBudget.Split (edge g47) (edge g25)) :=
  ⟨⟨k320113304v1x0Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k320113304v1x0Pkeep : Finset (Fin 16) := {1,0,2,6}
private theorem k320113304v1x0Psafe : ∀ i∈k320113304v1x0Pkeep,i=1 ∨ orient (edge PortBatch.entry320113304.tree) (!false) 1 i := by unfold orient; decide

private theorem k320113304v1x0Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry320113304.tree) 1 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g47) (edge g25)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg47) (by exact @boundg25) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k320113304v1x0Pcut (by exact @PortBatch.case320113304) (by exact @forest) k320113304v1x0Pkeep k320113304v1x0Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k320113304v1x0Pkeep.card=4 by decide]; omega

private theorem k320113304v1x0Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g47) (edge g25)) (.inl 0) true s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g47 0 true g48 (by decide)
  let keep : Finset (Fin 8) := {0,1,4}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g47) (!true) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g25) cut keep safe (by exact @boundg47) (by exact @boundg48) (by exact @boundg25) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

private def k320113304v1x0Qmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6)]).get
private def k320113304v1x0Qcut : Cut (edge PortBatch.entry320113304.tree) 0 true (ForestBudget.Split (edge g55) (edge g48)) :=
  ⟨⟨k320113304v1x0Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k320113304v1x0Qkeep : Finset (Fin 16) := {0,1,9,12}
private theorem k320113304v1x0Qsafe : ∀ i∈k320113304v1x0Qkeep,i=0 ∨ orient (edge PortBatch.entry320113304.tree) (!true) 0 i := by unfold orient; decide

private theorem k320113304v1x0Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry320113304.tree) 0 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g55) (edge g48)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg55) (by exact @boundg48) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k320113304v1x0Qcut (by exact @PortBatch.case320113304) (by exact @forest) k320113304v1x0Qkeep k320113304v1x0Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k320113304v1x0Qkeep.card=4 by decide]; omega

private theorem k320113304v1x0Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g55) (edge g48)) (.inl 0) false s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g55 0 false g25 (by decide)
  let keep : Finset (Fin 8) := {0,1,5}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g55) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g48) cut keep safe (by exact @boundg55) (by exact @boundg25) (by exact @boundg48) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair320113304v1x0 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry320113304.tree) 1 false r) (.inl 0) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k320113304v1x0Pcut k320113304v1x0Qcut (.inl 0) (.inl 0) rfl rfl k320113304v1x0Pkeep k320113304v1x0Qkeep k320113304v1x0Psafe k320113304v1x0Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (14+2*s) (16+s)) (max (14+2*r) (16+r))
    (by exact @k320113304v1x0Paxis r) (by exact @k320113304v1x0Qaxis s) (by exact @k320113304v1x0Pforest s) (by exact @k320113304v1x0Qforest r) _ R ht room
  rw [Fintype.card_fin,show k320113304v1x0Pkeep.card=4 by decide,show k320113304v1x0Qkeep.card=4 by decide]; omega

noncomputable def item320113304v1x0 : Entry := ⟨"c16-320113304",PortBatch.entry320113304.tree,1,0,fun r s => by exact @pair320113304v1x0 r s⟩

private def k320113308v1x0Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7)]).get
private def k320113308v1x0Pcut : Cut (edge PortBatch.entry320113308.tree) 1 false (ForestBudget.Split (edge g49) (edge g25)) :=
  ⟨⟨k320113308v1x0Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k320113308v1x0Pkeep : Finset (Fin 16) := {1,0,2,6}
private theorem k320113308v1x0Psafe : ∀ i∈k320113308v1x0Pkeep,i=1 ∨ orient (edge PortBatch.entry320113308.tree) (!false) 1 i := by unfold orient; decide

private theorem k320113308v1x0Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry320113308.tree) 1 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g49) (edge g25)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg49) (by exact @boundg25) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k320113308v1x0Pcut (by exact @PortBatch.case320113308) (by exact @forest) k320113308v1x0Pkeep k320113308v1x0Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k320113308v1x0Pkeep.card=4 by decide]; omega

private theorem k320113308v1x0Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g49) (edge g25)) (.inl 0) true s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g49 0 true g50 (by decide)
  let keep : Finset (Fin 8) := {0,1,4}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g49) (!true) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g25) cut keep safe (by exact @boundg49) (by exact @boundg50) (by exact @boundg25) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

private def k320113308v1x0Qmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6)]).get
private def k320113308v1x0Qcut : Cut (edge PortBatch.entry320113308.tree) 0 true (ForestBudget.Split (edge g55) (edge g50)) :=
  ⟨⟨k320113308v1x0Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k320113308v1x0Qkeep : Finset (Fin 16) := {0,1,9,12}
private theorem k320113308v1x0Qsafe : ∀ i∈k320113308v1x0Qkeep,i=0 ∨ orient (edge PortBatch.entry320113308.tree) (!true) 0 i := by unfold orient; decide

private theorem k320113308v1x0Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry320113308.tree) 0 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g55) (edge g50)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg55) (by exact @boundg50) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k320113308v1x0Qcut (by exact @PortBatch.case320113308) (by exact @forest) k320113308v1x0Qkeep k320113308v1x0Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k320113308v1x0Qkeep.card=4 by decide]; omega

private theorem k320113308v1x0Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g55) (edge g50)) (.inl 0) false s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g55 0 false g25 (by decide)
  let keep : Finset (Fin 8) := {0,1,5}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g55) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g50) cut keep safe (by exact @boundg55) (by exact @boundg25) (by exact @boundg50) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair320113308v1x0 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry320113308.tree) 1 false r) (.inl 0) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k320113308v1x0Pcut k320113308v1x0Qcut (.inl 0) (.inl 0) rfl rfl k320113308v1x0Pkeep k320113308v1x0Qkeep k320113308v1x0Psafe k320113308v1x0Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (14+2*s) (16+s)) (max (14+2*r) (16+r))
    (by exact @k320113308v1x0Paxis r) (by exact @k320113308v1x0Qaxis s) (by exact @k320113308v1x0Pforest s) (by exact @k320113308v1x0Qforest r) _ R ht room
  rw [Fintype.card_fin,show k320113308v1x0Pkeep.card=4 by decide,show k320113308v1x0Qkeep.card=4 by decide]; omega

noncomputable def item320113308v1x0 : Entry := ⟨"c16-320113308",PortBatch.entry320113308.tree,1,0,fun r s => by exact @pair320113308v1x0 r s⟩

def g57 : Edges 7 := [(1,0), (1,2), (4,3), (5,3), (6,3)]

theorem boundg57 : Universal (edge g57) 8 :=
  LeafCertificates.relabel g57 g48 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg48) (by decide)

private def k326495930v0x1Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6)]).get
private def k326495930v0x1Pcut : Cut (edge PortBatch.entry326495930.tree) 0 false (ForestBudget.Split (edge g47) (edge g57)) :=
  ⟨⟨k326495930v0x1Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k326495930v0x1Pkeep : Finset (Fin 16) := {0,1,9,12}
private theorem k326495930v0x1Psafe : ∀ i∈k326495930v0x1Pkeep,i=0 ∨ orient (edge PortBatch.entry326495930.tree) (!false) 0 i := by unfold orient; decide

private theorem k326495930v0x1Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry326495930.tree) 0 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g47) (edge g57)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg47) (by exact @boundg57) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k326495930v0x1Pcut (by exact @PortBatch.case326495930) (by exact @forest) k326495930v0x1Pkeep k326495930v0x1Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k326495930v0x1Pkeep.card=4 by decide]; omega

private theorem k326495930v0x1Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g47) (edge g57)) (.inl 0) true s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g47 0 true g48 (by decide)
  let keep : Finset (Fin 8) := {0,1,4}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g47) (!true) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g57) cut keep safe (by exact @boundg47) (by exact @boundg48) (by exact @boundg57) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

def g58 : Edges 8 := [(0,1), (0,4), (2,1), (2,3), (5,4), (6,4), (7,4)]

theorem boundg58 : Universal (edge g58) 14 :=
  LeafCertificates.relabel g58 g47 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg47) (by decide)

private def k326495930v0x1Qmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7)]).get
private def k326495930v0x1Qcut : Cut (edge PortBatch.entry326495930.tree) 1 true (ForestBudget.Split (edge g58) (edge g48)) :=
  ⟨⟨k326495930v0x1Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k326495930v0x1Qkeep : Finset (Fin 16) := {1,0,2,5}
private theorem k326495930v0x1Qsafe : ∀ i∈k326495930v0x1Qkeep,i=1 ∨ orient (edge PortBatch.entry326495930.tree) (!true) 1 i := by unfold orient; decide

private theorem k326495930v0x1Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry326495930.tree) 1 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g58) (edge g48)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg58) (by exact @boundg48) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k326495930v0x1Qcut (by exact @PortBatch.case326495930) (by exact @forest) k326495930v0x1Qkeep k326495930v0x1Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k326495930v0x1Qkeep.card=4 by decide]; omega

private theorem k326495930v0x1Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g58) (edge g48)) (.inl 0) false s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g58 0 false g57 (by decide)
  let keep : Finset (Fin 8) := {0,1,4}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g58) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g48) cut keep safe (by exact @boundg58) (by exact @boundg57) (by exact @boundg48) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair326495930v0x1 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry326495930.tree) 0 false r) (.inl 1) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k326495930v0x1Pcut k326495930v0x1Qcut (.inl 0) (.inl 0) rfl rfl k326495930v0x1Pkeep k326495930v0x1Qkeep k326495930v0x1Psafe k326495930v0x1Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (14+2*s) (16+s)) (max (14+2*r) (16+r))
    (by exact @k326495930v0x1Paxis r) (by exact @k326495930v0x1Qaxis s) (by exact @k326495930v0x1Pforest s) (by exact @k326495930v0x1Qforest r) _ R ht room
  rw [Fintype.card_fin,show k326495930v0x1Pkeep.card=4 by decide,show k326495930v0x1Qkeep.card=4 by decide]; omega

noncomputable def item326495930v0x1 : Entry := ⟨"c16-326495930",PortBatch.entry326495930.tree,0,1,fun r s => by exact @pair326495930v0x1 r s⟩

def g59 : Edges 7 := [(0,1), (2,1), (4,3), (5,3), (6,3)]

theorem boundg59 : Universal (edge g59) 8 :=
  LeafCertificates.relabel g59 g50 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg50) (by decide)

private def k326495956v0x1Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6)]).get
private def k326495956v0x1Pcut : Cut (edge PortBatch.entry326495956.tree) 0 false (ForestBudget.Split (edge g49) (edge g59)) :=
  ⟨⟨k326495956v0x1Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k326495956v0x1Pkeep : Finset (Fin 16) := {0,1,9,12}
private theorem k326495956v0x1Psafe : ∀ i∈k326495956v0x1Pkeep,i=0 ∨ orient (edge PortBatch.entry326495956.tree) (!false) 0 i := by unfold orient; decide

private theorem k326495956v0x1Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry326495956.tree) 0 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g49) (edge g59)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg49) (by exact @boundg59) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k326495956v0x1Pcut (by exact @PortBatch.case326495956) (by exact @forest) k326495956v0x1Pkeep k326495956v0x1Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k326495956v0x1Pkeep.card=4 by decide]; omega

private theorem k326495956v0x1Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g49) (edge g59)) (.inl 0) true s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g49 0 true g50 (by decide)
  let keep : Finset (Fin 8) := {0,1,4}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g49) (!true) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g59) cut keep safe (by exact @boundg49) (by exact @boundg50) (by exact @boundg59) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

def g60 : Edges 8 := [(0,1), (0,4), (1,2), (3,2), (5,4), (6,4), (7,4)]

theorem boundg60 : Universal (edge g60) 14 :=
  LeafCertificates.relabel g60 g49 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg49) (by decide)

private def k326495956v0x1Qmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7)]).get
private def k326495956v0x1Qcut : Cut (edge PortBatch.entry326495956.tree) 1 true (ForestBudget.Split (edge g60) (edge g50)) :=
  ⟨⟨k326495956v0x1Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k326495956v0x1Qkeep : Finset (Fin 16) := {1,0,2,5}
private theorem k326495956v0x1Qsafe : ∀ i∈k326495956v0x1Qkeep,i=1 ∨ orient (edge PortBatch.entry326495956.tree) (!true) 1 i := by unfold orient; decide

private theorem k326495956v0x1Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry326495956.tree) 1 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g60) (edge g50)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg60) (by exact @boundg50) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k326495956v0x1Qcut (by exact @PortBatch.case326495956) (by exact @forest) k326495956v0x1Qkeep k326495956v0x1Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k326495956v0x1Qkeep.card=4 by decide]; omega

private theorem k326495956v0x1Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g60) (edge g50)) (.inl 0) false s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g60 0 false g59 (by decide)
  let keep : Finset (Fin 8) := {0,1,4}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g60) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g50) cut keep safe (by exact @boundg60) (by exact @boundg59) (by exact @boundg50) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair326495956v0x1 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry326495956.tree) 0 false r) (.inl 1) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k326495956v0x1Pcut k326495956v0x1Qcut (.inl 0) (.inl 0) rfl rfl k326495956v0x1Pkeep k326495956v0x1Qkeep k326495956v0x1Psafe k326495956v0x1Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (14+2*s) (16+s)) (max (14+2*r) (16+r))
    (by exact @k326495956v0x1Paxis r) (by exact @k326495956v0x1Qaxis s) (by exact @k326495956v0x1Pforest s) (by exact @k326495956v0x1Qforest r) _ R ht room
  rw [Fintype.card_fin,show k326495956v0x1Pkeep.card=4 by decide,show k326495956v0x1Qkeep.card=4 by decide]; omega

noncomputable def item326495956v0x1 : Entry := ⟨"c16-326495956",PortBatch.entry326495956.tree,0,1,fun r s => by exact @pair326495956v0x1 r s⟩

private def k326495960v0x1Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6)]).get
private def k326495960v0x1Pcut : Cut (edge PortBatch.entry326495960.tree) 0 false (ForestBudget.Split (edge g49) (edge g57)) :=
  ⟨⟨k326495960v0x1Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k326495960v0x1Pkeep : Finset (Fin 16) := {0,1,9,12}
private theorem k326495960v0x1Psafe : ∀ i∈k326495960v0x1Pkeep,i=0 ∨ orient (edge PortBatch.entry326495960.tree) (!false) 0 i := by unfold orient; decide

private theorem k326495960v0x1Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry326495960.tree) 0 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g49) (edge g57)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg49) (by exact @boundg57) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k326495960v0x1Pcut (by exact @PortBatch.case326495960) (by exact @forest) k326495960v0x1Pkeep k326495960v0x1Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k326495960v0x1Pkeep.card=4 by decide]; omega

private theorem k326495960v0x1Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g49) (edge g57)) (.inl 0) true s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g49 0 true g50 (by decide)
  let keep : Finset (Fin 8) := {0,1,4}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g49) (!true) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g57) cut keep safe (by exact @boundg49) (by exact @boundg50) (by exact @boundg57) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

private def k326495960v0x1Qmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7)]).get
private def k326495960v0x1Qcut : Cut (edge PortBatch.entry326495960.tree) 1 true (ForestBudget.Split (edge g58) (edge g50)) :=
  ⟨⟨k326495960v0x1Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k326495960v0x1Qkeep : Finset (Fin 16) := {1,0,2,5}
private theorem k326495960v0x1Qsafe : ∀ i∈k326495960v0x1Qkeep,i=1 ∨ orient (edge PortBatch.entry326495960.tree) (!true) 1 i := by unfold orient; decide

private theorem k326495960v0x1Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry326495960.tree) 1 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g58) (edge g50)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg58) (by exact @boundg50) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k326495960v0x1Qcut (by exact @PortBatch.case326495960) (by exact @forest) k326495960v0x1Qkeep k326495960v0x1Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k326495960v0x1Qkeep.card=4 by decide]; omega

private theorem k326495960v0x1Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g58) (edge g50)) (.inl 0) false s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g58 0 false g57 (by decide)
  let keep : Finset (Fin 8) := {0,1,4}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g58) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g50) cut keep safe (by exact @boundg58) (by exact @boundg57) (by exact @boundg50) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair326495960v0x1 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry326495960.tree) 0 false r) (.inl 1) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k326495960v0x1Pcut k326495960v0x1Qcut (.inl 0) (.inl 0) rfl rfl k326495960v0x1Pkeep k326495960v0x1Qkeep k326495960v0x1Psafe k326495960v0x1Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (14+2*s) (16+s)) (max (14+2*r) (16+r))
    (by exact @k326495960v0x1Paxis r) (by exact @k326495960v0x1Qaxis s) (by exact @k326495960v0x1Pforest s) (by exact @k326495960v0x1Qforest r) _ R ht room
  rw [Fintype.card_fin,show k326495960v0x1Pkeep.card=4 by decide,show k326495960v0x1Qkeep.card=4 by decide]; omega

noncomputable def item326495960v0x1 : Entry := ⟨"c16-326495960",PortBatch.entry326495960.tree,0,1,fun r s => by exact @pair326495960v0x1 r s⟩

def g61 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7)]

def g62 : Edges 7 := [(0,1), (0,2), (0,3), (4,5), (4,6)]

theorem boundg61 : Universal (edge g61) 14 :=
  LeafCertificates.relabel g61 g44 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg44) (by decide)

theorem boundg62 : Universal (edge g62) 8 :=
  LeafCertificates.relabel g62 g59 ([3, 4, 5, 6, 1, 0, 2]).get true (by decide) (by decide) (by exact @boundg59) (by decide)

private def k327143148v0x1Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6)]).get
private def k327143148v0x1Pcut : Cut (edge PortBatch.entry327143148.tree) 0 false (ForestBudget.Split (edge g61) (edge g42)) :=
  ⟨⟨k327143148v0x1Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k327143148v0x1Pkeep : Finset (Fin 16) := {0,1,9,13}
private theorem k327143148v0x1Psafe : ∀ i∈k327143148v0x1Pkeep,i=0 ∨ orient (edge PortBatch.entry327143148.tree) (!false) 0 i := by unfold orient; decide

private theorem k327143148v0x1Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry327143148.tree) 0 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g61) (edge g42)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg61) (by exact @boundg42) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k327143148v0x1Pcut (by exact @PortBatch.case327143148) (by exact @forest) k327143148v0x1Pkeep k327143148v0x1Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k327143148v0x1Pkeep.card=4 by decide]; omega

private theorem k327143148v0x1Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g61) (edge g42)) (.inl 0) true s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g61 0 true g62 (by decide)
  let keep : Finset (Fin 8) := {0,1,5}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g61) (!true) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g42) cut keep safe (by exact @boundg61) (by exact @boundg62) (by exact @boundg42) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

private def k327143148v0x1Qmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7)]).get
private def k327143148v0x1Qcut : Cut (edge PortBatch.entry327143148.tree) 1 true (ForestBudget.Split (edge g44) (edge g62)) :=
  ⟨⟨k327143148v0x1Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k327143148v0x1Qkeep : Finset (Fin 16) := {1,0,2,6}
private theorem k327143148v0x1Qsafe : ∀ i∈k327143148v0x1Qkeep,i=1 ∨ orient (edge PortBatch.entry327143148.tree) (!true) 1 i := by unfold orient; decide

private theorem k327143148v0x1Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry327143148.tree) 1 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g44) (edge g62)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg44) (by exact @boundg62) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k327143148v0x1Qcut (by exact @PortBatch.case327143148) (by exact @forest) k327143148v0x1Qkeep k327143148v0x1Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k327143148v0x1Qkeep.card=4 by decide]; omega

private theorem k327143148v0x1Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g44) (edge g62)) (.inl 0) false s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g44 0 false g42 (by decide)
  let keep : Finset (Fin 8) := {0,1,5}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g44) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g62) cut keep safe (by exact @boundg44) (by exact @boundg42) (by exact @boundg62) s R ht
  rw [Fintype.card_fin,show keep.card=3 by decide]; exact room

theorem pair327143148v0x1 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry327143148.tree) 0 false r) (.inl 1) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k327143148v0x1Pcut k327143148v0x1Qcut (.inl 0) (.inl 0) rfl rfl k327143148v0x1Pkeep k327143148v0x1Qkeep k327143148v0x1Psafe k327143148v0x1Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (14+2*s) (16+s)) (max (14+2*r) (16+r))
    (by exact @k327143148v0x1Paxis r) (by exact @k327143148v0x1Qaxis s) (by exact @k327143148v0x1Pforest s) (by exact @k327143148v0x1Qforest r) _ R ht room
  rw [Fintype.card_fin,show k327143148v0x1Pkeep.card=4 by decide,show k327143148v0x1Qkeep.card=4 by decide]; omega

noncomputable def item327143148v0x1 : Entry := ⟨"c16-327143148",PortBatch.entry327143148.tree,0,1,fun r s => by exact @pair327143148v0x1 r s⟩

def g63 : Edges 11 := [(0,1), (0,4), (2,1), (3,1), (5,4), (6,4), (7,4), (8,4), (9,0), (10,0)]

def g64 : Edges 10 := [(0,3), (4,3), (5,3), (6,3), (7,3), (8,0), (9,0)]

theorem boundg63 : Universal (edge g63) 17 :=
  LeafCertificates.relabel g63 PortBatch.g812 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg812) (by decide)

def g65 : Edges 8 := [(0,1), (2,1), (3,1), (4,1), (5,1), (6,0), (7,0)]

theorem boundg65 : Universal (edge g65) 13 :=
  LeafCertificates.relabel g65 PortBatch.g804 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg804) (by decide)

theorem boundg64 : Universal (edge g64) 13 :=
  combine_pieces g64 g65 g9 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 2 (by exact @boundg65) (by exact @boundg9) (by decide) (by decide)

private def k329254634v2x1Pmap : Fin 16 → Option (Fin 11 ⊕ Fin 4) := ([some (.inl 0), some (.inl 1), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inl 8), some (.inl 9), some (.inl 10)]).get
private def k329254634v2x1Pcut : Cut (edge PortBatch.entry329254634.tree) 2 false (ForestBudget.Split (edge g63) (edge g1)) :=
  ⟨⟨k329254634v2x1Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k329254634v2x1Pkeep : Finset (Fin 16) := {2,1,3,4,5,6}
private theorem k329254634v2x1Psafe : ∀ i∈k329254634v2x1Pkeep,i=2 ∨ orient (edge PortBatch.entry329254634.tree) (!false) 2 i := by unfold orient; decide

private theorem k329254634v2x1Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry329254634.tree) 2 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g63) (edge g1)) 17 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg63) (by exact @boundg1) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k329254634v2x1Pcut (by exact @PortBatch.case329254634) (by exact @forest) k329254634v2x1Pkeep k329254634v2x1Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k329254634v2x1Pkeep.card=6 by decide]; omega

private theorem k329254634v2x1Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g63) (edge g1)) (.inl 1) true s) (max (17+2*s) (20+s)) := by
  let cut := LeafCertificates.cut g63 1 true g64 (by decide)
  let keep : Finset (Fin 11) := {1,0,2,3}
  have safe : ∀ i∈keep,i=1 ∨ orient (edge g63) (!true) 1 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g1) cut keep safe (by exact @boundg63) (by exact @boundg64) (by exact @boundg1) s R ht
  rw [Fintype.card_fin,show keep.card=4 by decide]; exact room

private def k329254634v2x1Qmap : Fin 16 → Option (Fin 5 ⊕ Fin 10) := ([some (.inr 0), none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inr 7), some (.inr 8), some (.inr 9)]).get
private def k329254634v2x1Qcut : Cut (edge PortBatch.entry329254634.tree) 1 true (ForestBudget.Split (edge g10) (edge g64)) :=
  ⟨⟨k329254634v2x1Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k329254634v2x1Qkeep : Finset (Fin 16) := {1,0,2,7,8}
private theorem k329254634v2x1Qsafe : ∀ i∈k329254634v2x1Qkeep,i=1 ∨ orient (edge PortBatch.entry329254634.tree) (!true) 1 i := by unfold orient; decide

private theorem k329254634v2x1Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry329254634.tree) 1 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g10) (edge g64)) 18 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg10) (by exact @boundg64) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k329254634v2x1Qcut (by exact @PortBatch.case329254634) (by exact @forest) k329254634v2x1Qkeep k329254634v2x1Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k329254634v2x1Qkeep.card=5 by decide]; omega

private theorem k329254634v2x1Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g10) (edge g64)) (.inl 0) false s) (max (8+2*s) (18+s)) := by
  let cut := LeafCertificates.cut g10 0 false g1 (by decide)
  let keep : Finset (Fin 5) := {0,1,2,3,4}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g10) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g64) cut keep safe (by exact @boundg10) (by exact @boundg1) (by exact @boundg64) s R ht
  rw [Fintype.card_fin,show keep.card=5 by decide]; exact room

theorem pair329254634v2x1 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry329254634.tree) 2 false r) (.inl 1) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k329254634v2x1Pcut k329254634v2x1Qcut (.inl 1) (.inl 0) rfl rfl k329254634v2x1Pkeep k329254634v2x1Qkeep k329254634v2x1Psafe k329254634v2x1Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (17+2*s) (20+s)) (max (8+2*r) (18+r))
    (by exact @k329254634v2x1Paxis r) (by exact @k329254634v2x1Qaxis s) (by exact @k329254634v2x1Pforest s) (by exact @k329254634v2x1Qforest r) _ R ht room
  rw [Fintype.card_fin,show k329254634v2x1Pkeep.card=6 by decide,show k329254634v2x1Qkeep.card=5 by decide]; omega

noncomputable def item329254634v2x1 : Entry := ⟨"c16-329254634",PortBatch.entry329254634.tree,2,1,fun r s => by exact @pair329254634v2x1 r s⟩

def g66 : Edges 10 := [(0,1), (2,1), (3,1), (8,0), (9,0)]

theorem boundg66 : Universal (edge g66) 10 :=
  LeafCertificates.relabel g66 PortBatch.g813 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg813) (by decide)

private def k329254634v2x9Pmap : Fin 16 → Option (Fin 11 ⊕ Fin 4) := ([some (.inl 0), some (.inl 1), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inl 8), some (.inl 9), some (.inl 10)]).get
private def k329254634v2x9Pcut : Cut (edge PortBatch.entry329254634.tree) 2 false (ForestBudget.Split (edge g63) (edge g1)) :=
  ⟨⟨k329254634v2x9Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k329254634v2x9Pkeep : Finset (Fin 16) := {2,1,3,4,5,6}
private theorem k329254634v2x9Psafe : ∀ i∈k329254634v2x9Pkeep,i=2 ∨ orient (edge PortBatch.entry329254634.tree) (!false) 2 i := by unfold orient; decide

private theorem k329254634v2x9Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry329254634.tree) 2 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g63) (edge g1)) 17 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg63) (by exact @boundg1) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k329254634v2x9Pcut (by exact @PortBatch.case329254634) (by exact @forest) k329254634v2x9Pkeep k329254634v2x9Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k329254634v2x9Pkeep.card=6 by decide]; omega

private theorem k329254634v2x9Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g63) (edge g1)) (.inl 4) true s) (max (17+2*s) (15+s)) := by
  let cut := LeafCertificates.cut g63 4 true g66 (by decide)
  let keep : Finset (Fin 11) := {4,0,5,6,7,8}
  have safe : ∀ i∈keep,i=4 ∨ orient (edge g63) (!true) 4 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g1) cut keep safe (by exact @boundg63) (by exact @boundg66) (by exact @boundg1) s R ht
  rw [Fintype.card_fin,show keep.card=6 by decide]; exact room

def g67 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (7,1), (8,1), (9,0), (10,0)]

def g68 : Edges 10 := [(0,1), (6,1), (7,1), (8,0), (9,0)]

def g69 : Edges 11 := [(0,9), (0,10), (1,0), (1,2), (1,7), (1,8), (3,2), (4,2), (5,2), (6,2)]

def g70 : Edges 1 := []

theorem boundg70 : Universal (edge g70) 1 :=
  LeafCertificates.relabel g70 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 11 → ℕ := ([9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g69) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g69) middle0grade 18 8 9 {0}
    [(1,0,false,0), (2,1,true,0), (7,1,true,0), (8,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (9,0,true,0), (10,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g69) (edge g70) middle0grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg70) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g71 : Edges 10 := [(1,2), (1,3), (1,4), (1,5), (8,0), (9,0)]

def g72 : Edges 5 := [(3,0), (4,0)]

theorem boundg72 : Universal (edge g72) 5 :=
  LeafCertificates.relabel g72 g7 ([1, 3, 4, 0, 2]).get true (by decide) (by decide) (by exact @boundg7) (by decide)

theorem boundg71 : Universal (edge g71) 10 :=
  combine_pieces g71 g10 g72 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 5 (by exact @boundg10) (by exact @boundg72) (by decide) (by decide)

def g67p1 : Rule (edge g67) :=
  labelled_rule g67 g71 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg71) (by exact @boundg3) (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 10 :=
  LeafCertificates.relabel g68 g66 ([0, 1, 4, 5, 6, 7, 2, 3, 8, 9]).get false (by decide) (by decide) (by exact @boundg66) (by decide)

def g67p2 : Rule (edge g67) :=
  labelled_rule g67 g3 g68 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg68) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 18 :=
  ScoreSeed.by_scores ([g67p1, g67p2] : List (Rule (edge g67))).get 18 8 9 (by decide) (PortOrder.turn_middle (D:=edge g67) (E:=edge g69) (by decide) middle0 (by decide))

private def k329254634v2x9Qmap : Fin 16 → Option (Fin 11 ⊕ Fin 4) := ([some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inl 8), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inl 9), some (.inl 10)]).get
private def k329254634v2x9Qcut : Cut (edge PortBatch.entry329254634.tree) 9 true (ForestBudget.Split (edge g67) (edge g1)) :=
  ⟨⟨k329254634v2x9Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k329254634v2x9Qkeep : Finset (Fin 16) := {9,0,10,11,12,13}
private theorem k329254634v2x9Qsafe : ∀ i∈k329254634v2x9Qkeep,i=9 ∨ orient (edge PortBatch.entry329254634.tree) (!true) 9 i := by unfold orient; decide

private theorem k329254634v2x9Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry329254634.tree) 9 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g67) (edge g1)) 18 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg67) (by exact @boundg1) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k329254634v2x9Qcut (by exact @PortBatch.case329254634) (by exact @forest) k329254634v2x9Qkeep k329254634v2x9Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k329254634v2x9Qkeep.card=6 by decide]; omega

private theorem k329254634v2x9Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g67) (edge g1)) (.inl 2) false s) (max (18+2*s) (15+s)) := by
  let cut := LeafCertificates.cut g67 2 false g68 (by decide)
  let keep : Finset (Fin 11) := {2,1,3,4,5,6}
  have safe : ∀ i∈keep,i=2 ∨ orient (edge g67) (!false) 2 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g1) cut keep safe (by exact @boundg67) (by exact @boundg68) (by exact @boundg1) s R ht
  rw [Fintype.card_fin,show keep.card=6 by decide]; exact room

theorem pair329254634v2x9 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry329254634.tree) 2 false r) (.inl 9) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k329254634v2x9Pcut k329254634v2x9Qcut (.inl 4) (.inl 2) rfl rfl k329254634v2x9Pkeep k329254634v2x9Qkeep k329254634v2x9Psafe k329254634v2x9Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (17+2*s) (15+s)) (max (18+2*r) (15+r))
    (by exact @k329254634v2x9Paxis r) (by exact @k329254634v2x9Qaxis s) (by exact @k329254634v2x9Pforest s) (by exact @k329254634v2x9Qforest r) _ R ht room
  rw [Fintype.card_fin,show k329254634v2x9Pkeep.card=6 by decide,show k329254634v2x9Qkeep.card=6 by decide]; omega

noncomputable def item329254634v2x9 : Entry := ⟨"c16-329254634",PortBatch.entry329254634.tree,2,9,fun r s => by exact @pair329254634v2x9 r s⟩

def g73 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,0), (7,0)]

def g74 : Edges 7 := [(1,0), (2,0), (3,0), (4,0)]

def g75 : Edges 7 := [(0,1), (0,2), (0,3), (0,4)]

theorem boundg73 : Universal (edge g73) 14 :=
  LeafCertificates.relabel g73 PortBatch.g827 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg827) (by decide)

theorem boundg74 : Universal (edge g74) 8 :=
  LeafCertificates.relabel g74 PortBatch.g802 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg802) (by decide)

theorem boundg75 : Universal (edge g75) 8 :=
  LeafCertificates.relabel g75 g74 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg74) (by decide)

private def k329254946v0x1Pmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6)]).get
private def k329254946v0x1Pcut : Cut (edge PortBatch.entry329254946.tree) 0 false (ForestBudget.Split (edge g73) (edge g74)) :=
  ⟨⟨k329254946v0x1Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k329254946v0x1Pkeep : Finset (Fin 16) := {0,1,9,14,15}
private theorem k329254946v0x1Psafe : ∀ i∈k329254946v0x1Pkeep,i=0 ∨ orient (edge PortBatch.entry329254946.tree) (!false) 0 i := by unfold orient; decide

private theorem k329254946v0x1Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry329254946.tree) 0 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g73) (edge g74)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg73) (by exact @boundg74) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k329254946v0x1Pcut (by exact @PortBatch.case329254946) (by exact @forest) k329254946v0x1Pkeep k329254946v0x1Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k329254946v0x1Pkeep.card=5 by decide]; omega

private theorem k329254946v0x1Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g73) (edge g74)) (.inl 0) true s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g73 0 true g75 (by decide)
  let keep : Finset (Fin 8) := {0,1,6,7}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g73) (!true) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g74) cut keep safe (by exact @boundg73) (by exact @boundg75) (by exact @boundg74) s R ht
  rw [Fintype.card_fin,show keep.card=4 by decide]; exact room

def g76 : Edges 8 := [(0,1), (0,6), (0,7), (2,1), (3,1), (4,1), (5,1)]

theorem boundg76 : Universal (edge g76) 14 :=
  LeafCertificates.relabel g76 g73 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg73) (by decide)

private def k329254946v0x1Qmap : Fin 16 → Option (Fin 8 ⊕ Fin 7) := ([some (.inl 0), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inr 4), some (.inr 5), some (.inr 6), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7)]).get
private def k329254946v0x1Qcut : Cut (edge PortBatch.entry329254946.tree) 1 true (ForestBudget.Split (edge g76) (edge g75)) :=
  ⟨⟨k329254946v0x1Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k329254946v0x1Qkeep : Finset (Fin 16) := {1,0,2,7,8}
private theorem k329254946v0x1Qsafe : ∀ i∈k329254946v0x1Qkeep,i=1 ∨ orient (edge PortBatch.entry329254946.tree) (!true) 1 i := by unfold orient; decide

private theorem k329254946v0x1Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry329254946.tree) 1 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g76) (edge g75)) 16 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg76) (by exact @boundg75) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k329254946v0x1Qcut (by exact @PortBatch.case329254946) (by exact @forest) k329254946v0x1Qkeep k329254946v0x1Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k329254946v0x1Qkeep.card=5 by decide]; omega

private theorem k329254946v0x1Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g76) (edge g75)) (.inl 0) false s) (max (14+2*s) (16+s)) := by
  let cut := LeafCertificates.cut g76 0 false g74 (by decide)
  let keep : Finset (Fin 8) := {0,1,6,7}
  have safe : ∀ i∈keep,i=0 ∨ orient (edge g76) (!false) 0 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g75) cut keep safe (by exact @boundg76) (by exact @boundg74) (by exact @boundg75) s R ht
  rw [Fintype.card_fin,show keep.card=4 by decide]; exact room

theorem pair329254946v0x1 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry329254946.tree) 0 false r) (.inl 1) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k329254946v0x1Pcut k329254946v0x1Qcut (.inl 0) (.inl 0) rfl rfl k329254946v0x1Pkeep k329254946v0x1Qkeep k329254946v0x1Psafe k329254946v0x1Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (14+2*s) (16+s)) (max (14+2*r) (16+r))
    (by exact @k329254946v0x1Paxis r) (by exact @k329254946v0x1Qaxis s) (by exact @k329254946v0x1Pforest s) (by exact @k329254946v0x1Qforest r) _ R ht room
  rw [Fintype.card_fin,show k329254946v0x1Pkeep.card=5 by decide,show k329254946v0x1Qkeep.card=5 by decide]; omega

noncomputable def item329254946v0x1 : Entry := ⟨"c16-329254946",PortBatch.entry329254946.tree,0,1,fun r s => by exact @pair329254946v0x1 r s⟩

def g77 : Edges 11 := [(0,1), (0,4), (0,9), (0,10), (2,1), (3,1), (5,4), (6,4), (7,4), (8,4)]

def g78 : Edges 10 := [(0,1), (0,8), (0,9), (2,1), (3,1)]

def g79 : Edges 10 := [(1,0), (2,0), (4,3), (5,3), (6,3), (7,3)]

def g80 : Edges 5 := [(1,0), (2,0)]

theorem boundg80 : Universal (edge g80) 5 :=
  LeafCertificates.relabel g80 g72 ([0, 3, 4, 1, 2]).get false (by decide) (by decide) (by exact @boundg72) (by decide)

theorem boundg79 : Universal (edge g79) 10 :=
  combine_pieces g79 g11 g80 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    8 5 (by exact @boundg11) (by exact @boundg80) (by decide) (by decide)

def g77p0 : Rule (edge g77) :=
  labelled_rule g77 g3 g79 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg79) (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 20 :=
  by_window ([g77p0] : List (Rule (edge g77))).get 20 0 10 (by decide) (by decide)

def g81 : Edges 6 := [(0,1), (0,4), (0,5), (2,1), (3,1)]

def g81p0 : Rule (edge g81) :=
  labelled_rule g81 g3 g80 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg80) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 10 :=
  by_window ([g81p0] : List (Rule (edge g81))).get 10 0 5 (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 10 :=
  combine_pieces g78 g81 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5]).get
    10 4 (by exact @boundg81) (by exact @boundg1) (by decide) (by decide)

private def k329254946v2x9Pmap : Fin 16 → Option (Fin 11 ⊕ Fin 4) := ([some (.inl 0), some (.inl 1), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inl 8), some (.inl 9), some (.inl 10)]).get
private def k329254946v2x9Pcut : Cut (edge PortBatch.entry329254946.tree) 2 false (ForestBudget.Split (edge g77) (edge g1)) :=
  ⟨⟨k329254946v2x9Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k329254946v2x9Pkeep : Finset (Fin 16) := {2,1,3,4,5,6}
private theorem k329254946v2x9Psafe : ∀ i∈k329254946v2x9Pkeep,i=2 ∨ orient (edge PortBatch.entry329254946.tree) (!false) 2 i := by unfold orient; decide

private theorem k329254946v2x9Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry329254946.tree) 2 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g77) (edge g1)) 20 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg77) (by exact @boundg1) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k329254946v2x9Pcut (by exact @PortBatch.case329254946) (by exact @forest) k329254946v2x9Pkeep k329254946v2x9Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k329254946v2x9Pkeep.card=6 by decide]; omega

private theorem k329254946v2x9Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g77) (edge g1)) (.inl 4) true s) (max (20+2*s) (15+s)) := by
  let cut := LeafCertificates.cut g77 4 true g78 (by decide)
  let keep : Finset (Fin 11) := {4,0,5,6,7,8}
  have safe : ∀ i∈keep,i=4 ∨ orient (edge g77) (!true) 4 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g1) cut keep safe (by exact @boundg77) (by exact @boundg78) (by exact @boundg1) s R ht
  rw [Fintype.card_fin,show keep.card=6 by decide]; exact room

def g82 : Edges 11 := [(0,1), (0,9), (0,10), (2,1), (2,3), (2,4), (2,5), (2,6), (7,1), (8,1)]

def g83 : Edges 10 := [(0,1), (0,8), (0,9), (6,1), (7,1)]

theorem boundg82 : Universal (edge g82) 20 :=
  LeafCertificates.relabel g82 g77 ([1, 0, 4, 5, 6, 7, 8, 9, 10, 2, 3]).get true (by decide) (by decide) (by exact @boundg77) (by decide)

theorem boundg83 : Universal (edge g83) 10 :=
  LeafCertificates.relabel g83 g78 ([0, 1, 4, 5, 6, 7, 2, 3, 8, 9]).get false (by decide) (by decide) (by exact @boundg78) (by decide)

private def k329254946v2x9Qmap : Fin 16 → Option (Fin 11 ⊕ Fin 4) := ([some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inl 8), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inl 9), some (.inl 10)]).get
private def k329254946v2x9Qcut : Cut (edge PortBatch.entry329254946.tree) 9 true (ForestBudget.Split (edge g82) (edge g1)) :=
  ⟨⟨k329254946v2x9Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k329254946v2x9Qkeep : Finset (Fin 16) := {9,0,10,11,12,13}
private theorem k329254946v2x9Qsafe : ∀ i∈k329254946v2x9Qkeep,i=9 ∨ orient (edge PortBatch.entry329254946.tree) (!true) 9 i := by unfold orient; decide

private theorem k329254946v2x9Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry329254946.tree) 9 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g82) (edge g1)) 20 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg82) (by exact @boundg1) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k329254946v2x9Qcut (by exact @PortBatch.case329254946) (by exact @forest) k329254946v2x9Qkeep k329254946v2x9Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k329254946v2x9Qkeep.card=6 by decide]; omega

private theorem k329254946v2x9Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g82) (edge g1)) (.inl 2) false s) (max (20+2*s) (15+s)) := by
  let cut := LeafCertificates.cut g82 2 false g83 (by decide)
  let keep : Finset (Fin 11) := {2,1,3,4,5,6}
  have safe : ∀ i∈keep,i=2 ∨ orient (edge g82) (!false) 2 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g1) cut keep safe (by exact @boundg82) (by exact @boundg83) (by exact @boundg1) s R ht
  rw [Fintype.card_fin,show keep.card=6 by decide]; exact room

theorem pair329254946v2x9 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry329254946.tree) 2 false r) (.inl 9) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k329254946v2x9Pcut k329254946v2x9Qcut (.inl 4) (.inl 2) rfl rfl k329254946v2x9Pkeep k329254946v2x9Qkeep k329254946v2x9Psafe k329254946v2x9Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (20+2*s) (15+s)) (max (20+2*r) (15+r))
    (by exact @k329254946v2x9Paxis r) (by exact @k329254946v2x9Qaxis s) (by exact @k329254946v2x9Pforest s) (by exact @k329254946v2x9Qforest r) _ R ht room
  rw [Fintype.card_fin,show k329254946v2x9Pkeep.card=6 by decide,show k329254946v2x9Qkeep.card=6 by decide]; omega

noncomputable def item329254946v2x9 : Entry := ⟨"c16-329254946",PortBatch.entry329254946.tree,2,9,fun r s => by exact @pair329254946v2x9 r s⟩

def g84 : Edges 11 := [(0,9), (1,0), (1,2), (1,7), (3,2), (4,2), (5,2), (6,2), (8,1), (10,0)]

def g85 : Edges 10 := [(0,8), (1,0), (1,6), (7,1), (9,0)]

theorem boundg84 : Universal (edge g84) 17 :=
  LeafCertificates.relabel g84 PortBatch.g909 ([1, 0, 4, 5, 6, 7, 8, 10, 9, 3, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg909) (by decide)

theorem boundg85 : Universal (edge g85) 10 :=
  LeafCertificates.relabel g85 PortBatch.g911 ([0, 1, 4, 5, 6, 7, 2, 3, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg911) (by decide)

private def k329255004v9x2Pmap : Fin 16 → Option (Fin 11 ⊕ Fin 4) := ([some (.inl 0), some (.inl 1), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inl 8), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inl 9), some (.inl 10)]).get
private def k329255004v9x2Pcut : Cut (edge PortBatch.entry329255004.tree) 9 false (ForestBudget.Split (edge g84) (edge g1)) :=
  ⟨⟨k329255004v9x2Pmap,by decide⟩,rfl,by decide⟩

private noncomputable def k329255004v9x2Pkeep : Finset (Fin 16) := {9,0,10,11,12,13}
private theorem k329255004v9x2Psafe : ∀ i∈k329255004v9x2Pkeep,i=9 ∨ orient (edge PortBatch.entry329255004.tree) (!false) 9 i := by unfold orient; decide

private theorem k329255004v9x2Paxis (t : ℕ) : Universal (Add (edge PortBatch.entry329255004.tree) 9 false t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g84) (edge g1)) 17 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg84) (by exact @boundg1) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k329255004v9x2Pcut (by exact @PortBatch.case329255004) (by exact @forest) k329255004v9x2Pkeep k329255004v9x2Psafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k329255004v9x2Pkeep.card=6 by decide]; omega

private theorem k329255004v9x2Pforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g84) (edge g1)) (.inl 2) true s) (max (17+2*s) (15+s)) := by
  let cut := LeafCertificates.cut g84 2 true g85 (by decide)
  let keep : Finset (Fin 11) := {2,1,3,4,5,6}
  have safe : ∀ i∈keep,i=2 ∨ orient (edge g84) (!true) 2 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g1) cut keep safe (by exact @boundg84) (by exact @boundg85) (by exact @boundg1) s R ht
  rw [Fintype.card_fin,show keep.card=6 by decide]; exact room

def g86 : Edges 11 := [(0,9), (1,0), (1,2), (3,1), (4,0), (4,5), (4,6), (4,7), (4,8), (10,0)]

def g87 : Edges 10 := [(0,8), (1,0), (1,2), (3,1), (9,0)]

theorem boundg86 : Universal (edge g86) 17 :=
  LeafCertificates.relabel g86 g84 ([1, 0, 10, 9, 2, 3, 4, 5, 6, 8, 7]).get true (by decide) (by decide) (by exact @boundg84) (by decide)

theorem boundg87 : Universal (edge g87) 10 :=
  LeafCertificates.relabel g87 g85 ([0, 1, 6, 7, 2, 3, 4, 5, 8, 9]).get false (by decide) (by decide) (by exact @boundg85) (by decide)

private def k329255004v9x2Qmap : Fin 16 → Option (Fin 11 ⊕ Fin 4) := ([some (.inl 0), some (.inl 1), none, some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3), some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inl 6), some (.inl 7), some (.inl 8), some (.inl 9), some (.inl 10)]).get
private def k329255004v9x2Qcut : Cut (edge PortBatch.entry329255004.tree) 2 true (ForestBudget.Split (edge g86) (edge g1)) :=
  ⟨⟨k329255004v9x2Qmap,by decide⟩,rfl,by decide⟩

private noncomputable def k329255004v9x2Qkeep : Finset (Fin 16) := {2,1,3,4,5,6}
private theorem k329255004v9x2Qsafe : ∀ i∈k329255004v9x2Qkeep,i=2 ∨ orient (edge PortBatch.entry329255004.tree) (!true) 2 i := by unfold orient; decide

private theorem k329255004v9x2Qaxis (t : ℕ) : Universal (Add (edge PortBatch.entry329255004.tree) 2 true t) (30+2*t) := by
  have forest : Universal (ForestBudget.Split (edge g86) (edge g1)) 17 := by
    intro V _ R ht room; apply ForestBudget.pack (by exact @boundg86) (by exact @boundg1) R ht
    simpa only [Fintype.card_fin] using room
  intro V _ R ht room
  apply transfer k329255004v9x2Qcut (by exact @PortBatch.case329255004) (by exact @forest) k329255004v9x2Qkeep k329255004v9x2Qsafe t (30+2*t) (by omega) _ R ht room
  rw [Fintype.card_fin,show k329255004v9x2Qkeep.card=6 by decide]; omega

private theorem k329255004v9x2Qforest (s : ℕ) : Universal (Add (ForestBudget.Split (edge g86) (edge g1)) (.inl 4) false s) (max (17+2*s) (15+s)) := by
  let cut := LeafCertificates.cut g86 4 false g87 (by decide)
  let keep : Finset (Fin 11) := {4,0,5,6,7,8}
  have safe : ∀ i∈keep,i=4 ∨ orient (edge g86) (!false) 4 i := by unfold orient; decide
  intro V _ R ht room
  apply surviving_component (H:=edge g1) cut keep safe (by exact @boundg86) (by exact @boundg87) (by exact @boundg1) s R ht
  rw [Fintype.card_fin,show keep.card=6 by decide]; exact room

theorem pair329255004v9x2 (r s : ℕ) : Universal (Add (Add (edge PortBatch.entry329255004.tree) 9 false r) (.inl 2) true s) (30+2*r+2*s) := by
  intro V _ R ht room
  apply two_pivots k329255004v9x2Pcut k329255004v9x2Qcut (.inl 2) (.inl 4) rfl rfl k329255004v9x2Pkeep k329255004v9x2Qkeep k329255004v9x2Psafe k329255004v9x2Qsafe
    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max (17+2*s) (15+s)) (max (17+2*r) (15+r))
    (by exact @k329255004v9x2Paxis r) (by exact @k329255004v9x2Qaxis s) (by exact @k329255004v9x2Pforest s) (by exact @k329255004v9x2Qforest r) _ R ht room
  rw [Fintype.card_fin,show k329255004v9x2Pkeep.card=6 by decide,show k329255004v9x2Qkeep.card=6 by decide]; omega

noncomputable def item329255004v9x2 : Entry := ⟨"c16-329255004",PortBatch.entry329255004.tree,9,2,fun r s => by exact @pair329255004v9x2 r s⟩

noncomputable def pairs : List Entry := [item013945478v3x2, item013956359v2x3, item016043136v8x2, item016043139v8x2, item028388366v8x2, item028388367v8x2, item215010824v0x1, item224619413v1x0, item224619416v1x0, item224681309v1x0, item224681313v1x0, item314128340v2x10, item320019001v0x1, item320019028v0x1, item320019029v0x1, item320113264v1x0, item320113268v1x0, item320113304v1x0, item320113308v1x0, item326495930v0x1, item326495956v0x1, item326495960v0x1, item327143148v0x1, item329254634v2x1, item329254634v2x9, item329254946v0x1, item329254946v2x9, item329255004v9x2]
theorem all_pairs (i : Fin 28) (r s : ℕ) : Universal (Add (Add (edge (pairs.get i).G) (pairs.get i).p false r) (.inl (pairs.get i).q) true s) (30+2*r+2*s) := by intro V _ R ht room; exact (pairs.get i).certified r s R ht room

end SumnerLocal.ThreeArmBounds.Pivot.CatalogPairs
