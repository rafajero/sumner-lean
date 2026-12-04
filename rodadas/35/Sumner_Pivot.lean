import Sumner_ForestBudget
import Sumner_RootDegrees

namespace SumnerLocal.ThreeArmBounds.Pivot
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped BigOperators

/-- Left labels may point into the pivot; the pivot may point to right labels.
A tree attaches one chosen vertex of each component. Extra unused arcs are harmless. -/
def Arc {U W : Type} (D : U → U → Prop) (E : W → W → Prop) :
    U ⊕ (W ⊕ Unit) → U ⊕ (W ⊕ Unit) → Prop
  | .inl u, .inl v => D u v
  | .inr (.inl u), .inr (.inl v) => E u v
  | .inl _, .inr (.inr _) => True
  | .inr (.inr _), .inr (.inl _) => True
  | _, _ => False

/-- A local certificate has two degree requirements and an unconditional
embedding in any host having a vertex which meets them simultaneously. -/
structure Rule {X : Type} (T : X → X → Prop) where
  incoming : ℕ
  outgoing : ℕ
  realize : ∀ {V : Type} [Fintype V] (R : V → V → Prop), Tournament R → ∀ v : V,
    incoming ≤ (nb (rev R) v).card → outgoing ≤ (nb R v).card → Embeds T R

theorem at_vertex {U W V : Type} [Fintype V] {D : U → U → Prop} {E : W → W → Prop}
    {p q : ℕ} (left : Universal D p) (right : Universal E q) (R : V → V → Prop)
    (ht : Tournament R) (y : V) (hi : p ≤ (nb (rev R) y).card) (ho : q ≤ (nb R y).card) :
    Embeds (Arc D E) R := by
  let I := nb (rev R) y
  let O := nb R y
  obtain ⟨f,fa⟩ := left _ (tournament_pull ht
    (Subtype.val_injective : Function.Injective (Subtype.val : (↑I : Type) → V)))
    (by rw [Fintype.card_coe]; exact hi)
  obtain ⟨g,ga⟩ := right _ (tournament_pull ht
    (Subtype.val_injective : Function.Injective (Subtype.val : (↑O : Type) → V)))
    (by rw [Fintype.card_coe]; exact ho)
  let F := f.trans (Function.Embedding.subtype _)
  let G := g.trans (Function.Embedding.subtype _)
  have back (u : U) : R (F u) y := (mem_nb (rev R) _ _).mp (f u).property
  have fore (v : W) : R y (G v) := (mem_nb R _ _).mp (g v).property
  let tail := combine G (point y) (fun v _ => ((ht _ _).mp (fore v)).1.symm)
  let both := combine F tail (by
    rintro u (v|_)
    · change F u ≠ G v
      intro same
      exact ((ht _ _).mp (back u)).2 (same.symm ▸ fore v)
    · exact ((ht _ _).mp (back u)).1)
  refine ⟨both,?_⟩
  rintro (x|x|z) (w|w|t) h
  all_goals try exact h.elim
  · exact fa x w h
  · exact back x
  · exact ga x w h
  · exact fore w

def from_forests {X U W : Type} {T : X → X → Prop} {D : U → U → Prop}
    {E : W → W → Prop} (i : X ↪ U ⊕ (W ⊕ Unit))
    (edges : ∀ u v, T u v → Arc D E (i u) (i v))
    (p q : ℕ) (left : Universal D p) (right : Universal E q) : Rule T where
  incoming := p
  outgoing := q
  realize R ht y hi ho := by
    obtain ⟨f,fa⟩ := at_vertex (D := D) (E := E) (p := p) (q := q)
      (by exact @left) (by exact @right) R ht y hi ho
    exact ⟨i.trans f,fun u v h => fa _ _ (edges u v h)⟩

theorem single {X : Type} {T : X → X → Prop} (P : Rule T) :
    Universal T ((2*P.incoming-1)+(2*P.outgoing-1)+1) := by
  intro V _ R ht room
  obtain ⟨y,_,hi,ho⟩ := Attachment.degrees_on R ht univ P.incoming P.outgoing
    (by rw [card_univ]; omega)
  exact P.realize R ht y hi ho

/-- Testing hosts of exactly M vertices suffices for all larger ones. -/
theorem of_exact {X : Type} {T : X → X → Prop} {M : ℕ}
    (on_fin : ∀ (R : Fin M → Fin M → Prop), Tournament R → Embeds T R) : Universal T M := by
  intro V _ R ht room
  obtain ⟨S,_,cs⟩ := le_card_iff_exists_subset_card.mp
    (show M ≤ (univ : Finset V).card by simpa using room)
  let i := labels S cs
  obtain ⟨f,arcs⟩ := on_fin (fun x y => R (i x) (i y)) (tournament_pull ht i.injective)
  exact ⟨f.trans i,arcs⟩

end SumnerLocal.ThreeArmBounds.Pivot
