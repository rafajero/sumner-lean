import Sumner_LabelledStars
import Mathlib.Combinatorics.Hall.Finite

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall
open Finset MixedBrooms.Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels
open scoped Classical

/-- A labelled graph with arbitrary oriented leaves attached at specified vertices. -/
def WithLeaves {H L : Type} (D : H → H → Prop) (p : L → H) (s : L → Bool) :
    H ⊕ L → H ⊕ L → Prop
  | .inl u, .inl v => D u v
  | .inl u, .inr j => p j = u ∧ s j = true
  | .inr j, .inl u => p j = u ∧ s j = false
  | .inr _, .inr _ => False

def Extends {H L V : Type} (D : H → H → Prop) (R : V → V → Prop)
    (p : L → H) (s : L → Bool) (f : H ↪ V) : Prop :=
  ∃ g : H ⊕ L ↪ V, (∀ i, g (.inl i) = f i) ∧
    ∀ u v, WithLeaves D p s u v → R (g u) (g v)

noncomputable def free {H V : Type} [Fintype H] [Fintype V] (f : H ↪ V) : Finset V :=
  (univ.map f)ᶜ

theorem mem_free {H V : Type} [Fintype H] [Fintype V] (f : H ↪ V) (x : V) :
    x ∈ free f ↔ ∀ i, f i ≠ x := by classical simp [free]

noncomputable def candidates {V : Type} (R : V → V → Prop) (U : Finset V) (s : Bool) (x : V) :=
  U.filter (orient R s x)

theorem mem_candidates {V : Type} (R : V → V → Prop) (U : Finset V) (s : Bool) (x y : V) :
    y ∈ candidates R U s x ↔ y ∈ U ∧ orient R s x y := by classical exact mem_filter

/-- Exact Hall test for extending this specific embedding of the non-leaf vertices. -/
theorem fixed_iff {H L V : Type} [Fintype H] [Finite L] [Fintype V]
    (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (f : H ↪ V) (body : ∀ i j, D i j → R (f i) (f j)) :
    Extends D R p s f ↔ ∀ J : Finset L, J.card ≤
      (J.biUnion (fun j => candidates R (free f) (s j) (f (p j)))).card := by
  classical
  rw [all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · rintro ⟨g,fixes,edges⟩
    refine ⟨fun j => g (.inr j), fun i j h => Sum.inr.inj (g.injective h), ?_⟩
    intro j
    apply (mem_candidates _ _ _ _ _).mpr
    refine ⟨(mem_free _ _).mpr (fun i eq => ?_), ?_⟩
    · exact Sum.noConfusion (g.injective ((fixes i).trans eq))
    · cases h : s j with
      | false =>
        simpa only [orient, Bool.false_eq_true, if_false, fixes] using
          edges (.inr j) (.inl (p j)) ⟨rfl,h⟩
      | true =>
        simpa only [orient, if_true, fixes] using
          edges (.inl (p j)) (.inr j) ⟨rfl,h⟩
  · rintro ⟨l,inj,allowed⟩
    have good j := (mem_candidates _ _ _ _ _).mp (allowed j)
    let g := combine f (⟨l,inj⟩ : L ↪ V) (fun i j => (mem_free _ _).mp (good j).1 i)
    refine ⟨g,fun _ => rfl,?_⟩
    rintro (u|i) (v|j) h
    · exact body u v h
    · obtain ⟨rfl,dir⟩ := h
      simpa only [dir,orient,if_true] using (good j).2
    · obtain ⟨rfl,dir⟩ := h
      simpa only [dir,orient,Bool.false_eq_true,if_false] using (good i).2
    · exact h.elim

/-- The set missed by a deficient group has at least n-1+(ell-m) vertices.
The same inequality applies after freezing other leaves, with ell adjusted accordingly. -/
theorem missed_size {V : Type} (U N : Finset V) (n ell m : ℕ) (inside : N ⊆ U)
    (positive : 0 < n) (room : n + ell ≤ U.card + 2) (deficit : N.card < m) (few : m ≤ ell) :
    n - 1 + (ell-m) ≤ (U \ N).card := by
  classical
  rw [card_sdiff inside]
  omega

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall
