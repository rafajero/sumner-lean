import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.RootBridge
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

/-- The sole cross edge joins the two specified roots. -/
def Link {X W : Type} (D : X → X → Prop) (p : X) (F : W → W → Prop) (x : W) :
    X ⊕ W → X ⊕ W → Prop
  | .inl i, .inl j => D i j
  | .inr i, .inr j => F i j
  | .inl i, .inr j => i=p ∧ j=x
  | _, _ => False

/-- A parent pattern and a marked branch both occur at z in K. Pack two
copies of K, then let their root-to-root arc determine which serves each role. -/
theorem common_root {X W Z : Type} [Fintype Z] (D : X → X → Prop) (p : X)
    (F : W → W → Prop) (x : W) (K : Z → Z → Prop) (i : X ↪ Z) (j : W ↪ Z)
    (same : i p=j x) (left : ∀ u v,D u v → K (i u) (i v))
    (right : ∀ u v,F u v → K (j u) (j v)) {B : ℕ} (bound : Universal K B) :
    Universal (Link D p F x) (Fintype.card Z+B) := by
  intro V _ R law size
  have pair : Universal (ForestBudget.Split K K) (max B (Fintype.card Z+B)) :=
    ForestBudget.pack (by exact @bound) (by exact @bound)
  obtain ⟨both,ba⟩ := pair R law (by omega)
  let first : Z ↪ V := Function.Embedding.inl.trans both
  let second : Z ↪ V := Function.Embedding.inr.trans both
  have fsep (u v : Z) : first u ≠ second v := fun h => Sum.noConfusion (both.injective h)
  have fa (u v : Z) (h : K u v) : R (first u) (first v) := ba (.inl u) (.inl v) h
  have sa (u v : Z) (h : K u v) : R (second u) (second v) := ba (.inr u) (.inr v) h
  have use (g h : Z ↪ V) (apart : ∀ u v,g u ≠ h v)
      (ga : ∀ u v,K u v → R (g u) (g v)) (ha : ∀ u v,K u v → R (h u) (h v))
      (bridge : R (g (i p)) (h (j x))) : Embeds (Link D p F x) R := by
    refine ⟨combine (i.trans g) (j.trans h) (fun u v => apart (i u) (j v)),?_⟩
    rintro (u|u) (v|v) arc
    · exact ga _ _ (left _ _ arc)
    · obtain ⟨rfl,rfl⟩ := arc; exact bridge
    · exact arc.elim
    · exact ha _ _ (right _ _ arc)
  by_cases e : R (first (i p)) (second (j x))
  · exact use first second fsep fa sa e
  · apply use second first (fun u v => (fsep v u).symm) sa fa
    rw [same] at *
    exact (law _ _).mpr ⟨(fsep _ _).symm,e⟩

/-- Two copies of the same rooted graph can always be joined at their roots. -/
theorem doubled {Z : Type} [Fintype Z] (K : Z → Z → Prop) (z : Z) {B : ℕ}
    (bound : Universal K B) : Universal (Link K z K z) (Fintype.card Z+B) :=
  common_root K z K z K (.refl _) (.refl _) rfl (fun _ _ h => h) (fun _ _ h => h) (by exact @bound)

/-- Parent with a incoming and t outgoing leaves. The mark is its centre. -/
abbrev Star (a t : ℕ) := LeafTransfer.Add (LeafTransfer.Add (LeafTransfer.Empty Unit) () true t) (.inl ()) false a
abbrev center (a t : ℕ) : (Unit ⊕ Fin t) ⊕ Fin a := .inl (.inl ())

private def separate {W : Type} (a t : ℕ) :
    (Option W ⊕ Fin t) ⊕ Fin a ↪ (((Unit ⊕ Fin t) ⊕ Fin a) ⊕ W) :=
  ⟨fun v => match v with
    | .inl (.inl none) => .inl (.inl (.inl ()))
    | .inl (.inl (some w)) => .inr w
    | .inl (.inr j) => .inl (.inl (.inr j))
    | .inr i => .inl (.inr i),
   by rintro (((_|u)|i)|j) (((_|v)|k)|l) h <;> simp_all⟩

/-- Apply the root-to-root bridge to the original one-branch template. -/
theorem one_branch {W Z : Type} [DecidableEq W] [Fintype Z] (F : W → W → Prop) (x : W)
    (a t : ℕ) (K : Z → Z → Prop) (i : ((Unit ⊕ Fin t) ⊕ Fin a) ↪ Z) (j : W ↪ Z)
    (same : i (center a t)=j x) (star : ∀ u v,Star a t u v → K (i u) (i v))
    (branch : ∀ u v,F u v → K (j u) (j v)) {B : ℕ} (bound : Universal K B) :
    Universal (PendantPivot.Family F {x} a t) (Fintype.card Z+B) := by
  have joined : Universal (Link (Star a t) (center a t) F x) (Fintype.card Z+B) :=
    common_root (Star a t) (center a t) F x K i j same star branch (by exact @bound)
  intro V _ R ht room
  apply ForestBudget.transport (D:=PendantPivot.Family F {x} a t)
    (E:=Link (Star a t) (center a t) F x) (separate a t) _ (by exact @joined) R ht room
  rintro (((_|u)|i)|j) (((_|v)|k)|l) h <;>
    simp_all [separate,PendantPivot.Family,PendantPivot.Forward,PendantPivot.Trunk,
      Link,Star,center,LeafTransfer.Add,LeafTransfer.Empty]

end SumnerLocal.ThreeArmBounds.Pivot.RootBridge
