import Sumner_LeafAtSecondPivot
import Sumner_TwoPivotBases

namespace SumnerLocal.ThreeArmBounds.AdaptiveReserve.OppositePivots
open Finset MixedBrooms SinkExtension LeafTransfer Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open StarPacking (star_bound)

private abbrev D := Pivot.edge MatCase.seed
private abbrev A := Pivot.edge Pivot.TwoPivotBases.branch
private abbrev S (k : ℕ) := Option (Fin k)
private abbrev Fzero := ForestBudget.Split (StarPacking.Arc 6 false) (StarPacking.Arc 7 true)
private abbrev Fnine := ForestBudget.Split A (Empty (Fin 6))

/-- Original labels from Mat's c16-223998902, then r new predecessors of 0
and s new successors of 9. All three sets of labels are disjoint. -/
abbrev Family (r s : ℕ) := Add (Add (Pivot.edge MatCase.seed) 0 false r) (.inl 9) true s

private instance decStar (k b) : DecidableRel (StarPacking.Arc k b) := by
  rintro (_|_) (_|_) <;> unfold StarPacking.Arc <;> infer_instance
private instance decEmpty (U : Type) : DecidableRel (Empty U) := fun _ _ => isFalse id
private instance decSplit {U W : Type} {G : U → U → Prop} {H : W → W → Prop}
    [DecidableRel G] [DecidableRel H] : DecidableRel (ForestBudget.Split G H) := by
  rintro (i|i) (j|j) <;> unfold ForestBudget.Split <;> infer_instance
private instance decModel {U : Type} {G : U → U → Prop} [DecidableRel G] (b : Bool) :
    DecidableRel (Model G b) := by
  rintro (_|i) (_|j) <;> unfold Model <;> infer_instance
private instance decAdd {U : Type} [DecidableEq U] {G : U → U → Prop} [DecidableRel G]
    (p : U) (b : Bool) (r : ℕ) : DecidableRel (Add G p b r) := by
  rintro (i|i) (j|j) <;> unfold LeafTransfer.Add <;> infer_instance

private def zeroLabels : Fin 16 → Option (S 6 ⊕ S 7) :=
  ([none,some (.inr (some 0)),some (.inr none),some (.inr (some 1)),some (.inr (some 2)),
    some (.inr (some 3)),some (.inr (some 4)),some (.inr (some 5)),some (.inr (some 6)),
    some (.inl none),some (.inl (some 0)),some (.inl (some 1)),some (.inl (some 2)),
    some (.inl (some 3)),some (.inl (some 4)),some (.inl (some 5))] : List _).get
private def nineLabels : Fin 16 → Option (Fin 9 ⊕ Fin 6) :=
  ([some (.inl 0),some (.inl 1),some (.inl 2),some (.inl 3),some (.inl 4),some (.inl 5),
    some (.inl 6),some (.inl 7),some (.inl 8),none,some (.inr 0),some (.inr 1),some (.inr 2),
    some (.inr 3),some (.inr 4),some (.inr 5)] : List _).get
private def branchLabels : Fin 9 → Option (S 7) :=
  ([none,some (some 0),some none,some (some 1),some (some 2),some (some 3),some (some 4),
    some (some 5),some (some 6)] : List _).get

private def zeroCut : Cut D 0 false Fzero := ⟨⟨zeroLabels,by decide⟩,rfl,by decide⟩
private def nineCut : Cut D 9 true Fnine := ⟨⟨nineLabels,by decide⟩,rfl,by decide⟩
private def branchCut : Cut A 0 false (StarPacking.Arc 7 true) :=
  ⟨⟨branchLabels,by decide⟩,rfl,by decide⟩
private def starCut : Cut (StarPacking.Arc 6 false) none true (Empty (Fin 6)) :=
  ⟨Function.Embedding.refl _,rfl,by decide⟩

private theorem zeroForest : Universal Fzero 20 := by
  intro V _ R ht room
  obtain ⟨f,arcs⟩ := ForestBudget.pack (D:=StarPacking.Arc 7 true) (E:=StarPacking.Arc 6 false)
    (by exact @star_bound 7 true) (by exact @star_bound 6 false) R ht (by
      simpa only [Fintype.card_option,Fintype.card_fin] using room)
  refine ⟨(Equiv.sumComm _ _).toEmbedding.trans f,?_⟩
  rintro (u|u) (v|v) h <;> exact arcs _ _ h

private theorem nineForest : Universal Fnine 16 := by
  intro V _ R ht room
  exact ForestBudget.pack (D:=A) (E:=Empty (Fin 6)) (by exact @Pivot.TwoPivotBases.branch_bound)
    (by exact @empty_bound (Fin 6) _) R ht (by simpa only [Fintype.card_fin] using room)

private noncomputable def zeroSafe : Finset (Fin 16) := {0,1,9}
private noncomputable def nineSafe : Finset (Fin 16) := {0,9,10,11,12,13,14,15}
private theorem zsafe : ∀ i∈zeroSafe,i=0 ∨ D 0 i := by decide
private theorem nsafe : ∀ i∈nineSafe,i=9 ∨ D i 9 := by decide

private def oldPlusOne : Fin 16 ⊕ Fin 1 → Fin 17 := Sum.elim Fin.castSucc (fun _ => 16)
private def oldPlusTwo : Fin 16 ⊕ Fin 2 → Fin 18 :=
  Sum.elim (fun i => ⟨i.val,by omega⟩) ([16,17] : List _).get

private theorem zeroAxis (r : ℕ) : Universal (Add D 0 false r) (30+2*r) := by
  match r with
  | 0 =>
    intro V _ R ht room
    obtain ⟨f,h⟩ := MatCase.original_in_30 R ht room
    let code : Fin 16 ⊕ Fin 0 → Fin 16 := Sum.elim id Fin.elim0
    refine ⟨(⟨code,by decide⟩ : _ ↪ _).trans f,?_⟩
    rintro (i|i) (j|j) a
    · exact h i j a
    · exact j.elim0
    · exact i.elim0
    · exact i.elim0
  | 1 =>
    exact @ForestBudget.transport _ _ _ (Pivot.edge Pivot.TwoPivotBases.axis1)
      ⟨oldPlusOne,by decide⟩ (by decide) _ (by exact @Pivot.TwoPivotBases.case1)
  | 2 =>
    exact @ForestBudget.transport _ _ _ (Pivot.edge Pivot.TwoPivotBases.axis2)
      ⟨oldPlusTwo,by decide⟩ (by decide) _ (by exact @Pivot.TwoPivotBases.case2)
  | k+3 =>
    intro V _ R ht room
    apply transfer zeroCut (by exact @MatCase.original_in_30) (by exact @zeroForest)
      zeroSafe zsafe _ _ (by omega) _ R ht room
    rw [Fintype.card_fin,show zeroSafe.card=3 by decide]; omega

private theorem nineAxis (s : ℕ) : Universal (Add D 9 true s) (30+2*s) := by
  intro V _ R ht room
  apply transfer nineCut (by exact @MatCase.original_in_30) (by exact @nineForest)
    nineSafe nsafe _ _ (by omega) _ R ht room
  rw [Fintype.card_fin,show nineSafe.card=8 by decide]; omega

/-- Delete pivot 0: a mixed star at 9 followed by the eight-vertex outward star. -/
private theorem zeroForestMore (s : ℕ) : Universal (Add Fzero (.inl none) true s)
    (max (12+2*s) (21+s)) := by
  have mixed : Universal (Add (StarPacking.Arc 6 false) none true s) (12+2*s) := by
    intro V _ R ht room
    obtain ⟨x,_,hi,ho⟩ := Attachment.degrees_on R ht univ 6 s (by rw [card_univ]; omega)
    exact at_cut starCut (by exact @empty_bound (Fin 6) _) s R ht x ho hi
  intro V _ R ht room
  apply pack_add none true s (by exact @mixed) (by exact @star_bound 7 true) R ht
  simp only [Fintype.card_option,Fintype.card_fin] at *; omega

/-- Delete pivot 9: the surviving nine-vertex branch with its extra leaves
is embedded first. Its complement accommodates the six isolated labels. -/
private theorem nineForestMore (r : ℕ) : Universal (Add Fnine (.inl 0) false r)
    (max (16+2*r) (22+r)) := by
  have branch : Universal (Add A 0 false r) (max (16+2*r) (22+r)) := by
    intro V _ R ht room
    apply transfer branchCut (by exact @Pivot.TwoPivotBases.branch_bound) (by exact @star_bound 7 true)
      {0} (by intro i hi; exact Or.inl (mem_singleton.mp hi)) _ _ (by omega) _ R ht room
    simp only [Fintype.card_fin,card_singleton]; omega
  intro V _ R ht room
  apply pack_add 0 false r (by exact @branch) (by exact @empty_bound (Fin 6) _) R ht
  simp only [Fintype.card_fin] at *; omega

/-- Sumner's bound holds with independently varying numbers of leaves in
both previously unrestricted directions. -/
theorem all_counts (r s : ℕ) : Universal (Family r s) (2*(16+r+s)-2) := by
  intro V _ R ht room
  by_cases small : r≤s+6
  · let cut := nineCut.lift 0 (.inl 0) rfl false r
    let keep := nineSafe.map (Function.Embedding.inl : Fin 16 ↪ Fin 16 ⊕ Fin r)
    have safe : ∀ i∈keep,i=Sum.inl 9 ∨ orient (Add D 0 false r) (!true) (.inl 9) i := by
      intro i hi; obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      rcases nsafe j hj with rfl|a
      · exact Or.inl rfl
      · exact Or.inr a
    apply transfer cut (by exact @zeroAxis r) (by exact @nineForestMore r)
      keep safe s _ (by omega) _ R ht room
    simp only [keep,card_map,show nineSafe.card=8 by decide,Fintype.card_sum,Fintype.card_fin]; omega
  · let cut := zeroCut.lift 9 (.inl none) rfl true s
    apply swap D 0 9 false true r s (M:=2*(16+r+s)-2) _ R ht room
    intro W _ H law size
    apply transfer cut (by exact @nineAxis s) (by exact @zeroForestMore s)
      {Sum.inl 0} (by intro i hi; exact Or.inl (mem_singleton.mp hi)) r _ (by omega) _ H law size
    simp only [card_singleton,Fintype.card_sum,Fintype.card_fin]; omega

theorem one_each : Universal (Family 1 1) 34 := by exact @all_counts 1 1

end SumnerLocal.ThreeArmBounds.AdaptiveReserve.OppositePivots
