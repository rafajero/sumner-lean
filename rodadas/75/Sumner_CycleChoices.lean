import Sumner_OneSiteCycles

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite
open scoped Classical
variable {H V A : Type} {f g : H ↪ V} {x z : V}

/-- If each label uses its old or new value, injectivity propagates the new
choice forwards. Coverage of the target image propagates it backwards. -/
private theorem keep_step (a b h : A ↪ V) (e : Equiv.Perm A)
    (step : ∀ i, a (e i)=b i) (choice : ∀ i, h i=a i ∨ h i=b i)
    (onto : ∀ i, ∃ k, h k=b i) (i : A) : h i=b i ↔ h (e i)=b (e i) := by
  constructor
  · intro hi
    rcases choice (e i) with next | next
    · have fixed : e i=i := h.injective (next.trans ((step i).trans hi.symm))
      simpa only [fixed] using hi
    · exact next
  · intro next
    obtain ⟨k,hit⟩ := onto i
    rcases choice k with old | new
    · have key : k=e i := a.injective (old.symm.trans (hit.trans (step i).symm))
      subst k
      have fixed : e i=i := b.injective (next.symm.trans hit)
      simpa only [fixed] using next
    · have key : k=i := b.injective (new.symm.trans hit)
      simpa only [key] using hit

/-- Picking separately for every vertex adds no other injective states with
the target occupied sites. Each such state is already a whole-component choice. -/
theorem vertexwise_iff (E : OneSite f g x z) (h : H ↪ V) :
    (Set.range h=Set.range g ∧ ∀ i, h i=f i ∨ h i=g i) ↔
    ∃ S : Set E.Component, E.root∈S ∧ E.placement S=h := by
  classical
  constructor
  · rintro ⟨rangeEq,choices⟩
    have outside : x∉Set.range h := by rw [rangeEq]; exact E.endpoints.1.2
    let m := pad h x outside
    have pick : ∀ i : Option H, m i=E.before i ∨ m i=E.after i := by
      rintro (_|i)
      · exact Or.inr rfl
      · exact choices i
    have onto : ∀ i : Option H, ∃ k, m k=E.after i := by
      rintro (_|i)
      · exact ⟨none,rfl⟩
      · obtain ⟨j,hj⟩ := (show g i ∈ Set.range h by rw [rangeEq]; exact ⟨i,rfl⟩)
        exact ⟨some j,hj⟩
    have stable : ∀ {i j : Option H}, EqvGen E.Step i j → (m i=E.after i ↔ m j=E.after j) := by
      intro i j walk
      induction walk with
      | rel a b step =>
        have t : E.turn a=b := step
        rw [← t]
        exact keep_step _ _ m E.turn E.turn_spec pick onto a
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    let S : Set E.Component := {c | ∃ k, E.part k=c ∧ m k=E.after k}
    have member (i : H) : E.label i∈S ↔ h i=g i := by
      constructor
      · rintro ⟨k,eq,chosen⟩
        exact (stable ((E.part_eq_iff k (some i)).mp eq)).mp chosen
      · exact fun yes => ⟨some i,rfl,yes⟩
    refine ⟨S,⟨none,rfl,rfl⟩,Function.Embedding.ext (fun i => ?_)⟩
    rw [E.placed]
    split_ifs with yes
    · exact ((member i).mp yes).symm
    · exact ((choices i).resolve_right (fun eq => yes ((member i).mpr eq))).symm
  · rintro ⟨S,keep,rfl⟩
    refine ⟨E.same_range S keep,fun i => ?_⟩
    rw [E.placed]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- Exact characterization including injectivity, occupied sites and core edges. -/
theorem repair_iff (E : OneSite f g x z) (D : H → H → Prop) (R : V → V → Prop)
    (old : Preserves D R f) (new : Preserves D R g) (h : H ↪ V) :
    ((Set.range h=Set.range g ∧ ∀ i, h i=f i ∨ h i=g i) ∧ Preserves D R h) ↔
    ∃ S : Set E.Component, E.root∈S ∧ Closed (Forces D R f g E.label) S ∧ E.placement S=h := by
  constructor
  · rintro ⟨geom,valid⟩
    obtain ⟨S,keep,rfl⟩ := (E.vertexwise_iff h).mp geom
    exact ⟨S,keep,(legal_iff_closed D R f g old new E.label S).mp valid,rfl⟩
  · rintro ⟨S,keep,closed,rfl⟩
    exact ⟨(E.vertexwise_iff _).mpr ⟨S,keep,rfl⟩,(legal_iff_closed D R f g old new E.label S).mpr closed⟩

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite
