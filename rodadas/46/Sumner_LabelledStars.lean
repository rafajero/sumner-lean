import Sumner_StarPairs

namespace SumnerLocal.ThreeArmBounds.StarPacking
open Finset MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels
open scoped Classical

def Arc (k : ℕ) (outward : Bool) : Option (Fin k) → Option (Fin k) → Prop
  | none, some _ => outward=true
  | some _, none => outward=false
  | _, _ => False

noncomputable def place {V : Type} (c : V) (L : Finset V) {k : ℕ}
    (size : L.card=k) (outside : c∉L) : Option (Fin k) ↪ V where
  toFun := fun i => i.elim c (labels L size)
  inj' := by
    rintro (_|i) (_|j) eq
    · rfl
    · change c=labels L size j at eq
      exact False.elim (outside (eq ▸ labels_mem L size j))
    · change labels L size i=c at eq
      exact False.elim (outside (eq.symm ▸ labels_mem L size i))
    · exact congrArg some ((labels L size).injective eq)

theorem place_edges {V : Type} (R : V → V → Prop) (b) (c : V) (L : Finset V) {k}
    (size : L.card=k) (outside : c∉L) (edges : ∀ t∈L,orient R b c t) :
    ∀ i j, Arc k b i j → R (place c L size outside i) (place c L size outside j) := by
  rintro (_|i) (_|j) h
  · exact h.elim
  · cases h; exact edges _ (labels_mem L size j)
  · cases h; exact edges _ (labels_mem L size i)
  · exact h.elim

theorem star_bound (k : ℕ) (b : Bool) : Universal (Arc k b) (max 1 (2*k)) := by
  intro V _ R ht room
  obtain ⟨x,_,_,h⟩ := Attachment.degrees_on (orient R b) (orient_law ht b) univ 0 k
    (by rw [card_univ]; omega)
  obtain ⟨L,sub,cL⟩ := le_card_iff_exists_subset_card.mp h
  have edges (t) (ht' : t∈L) := (mem_filter.mp (sub ht')).2
  have nx : x∉L := fun hx => ((orient_law ht b _ _).mp (edges _ hx)).1 rfl
  exact ⟨place x L cL nx,place_edges _ _ _ _ cL nx edges⟩

/-- Two independently signed four-vertex stars in every tournament of order ≥ 9. -/
theorem pair_in_nine (b e : Bool) : Universal (ForestBudget.Split (Arc 3 b) (Arc 3 e)) 9 := by
  apply Pivot.of_exact
  intro R ht
  obtain ⟨x,L,S,cL,first,xs,ls,y,ys,d⟩ := choose_pair R ht b e (Fintype.card_fin 9)
  obtain ⟨J,sub,cJ⟩ := le_card_iff_exists_subset_card.mp d
  have second (t) (h : t∈J) := (mem_filter.mp (sub h)).2
  have inS (t) (h : t∈J) := (mem_filter.mp (sub h)).1
  have nx : x∉L := fun h => ((orient_law ht b _ _).mp (first _ h)).1 rfl
  have ny : y∉J := fun h => ((orient_law ht e _ _).mp (second _ h)).1 rfl
  let f := place x L cL nx
  let g := place y J cJ ny
  have sg (j) : g j∈S := by
    cases j with
    | none => exact ys
    | some j => exact inS _ (labels_mem J cJ j)
  let both := combine f g (by
    rintro (_|i) j eq
    · change x=g j at eq
      exact xs (eq ▸ sg j)
    · exact disjoint_left.mp ls (labels_mem L cL i) (eq ▸ sg j))
  refine ⟨both,?_⟩
  rintro (i|i) (j|j) h
  · exact place_edges _ _ _ _ cL nx first _ _ h
  · exact h.elim
  · exact h.elim
  · exact place_edges _ _ _ _ cJ ny second _ _ h

end SumnerLocal.ThreeArmBounds.StarPacking
