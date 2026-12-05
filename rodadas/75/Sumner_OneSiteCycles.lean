import Sumner_CycleImplications
import Sumner_PathSlide
import Mathlib.Logic.Equiv.Set

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion
open scoped Classical
variable {H V L : Type} {f g : H ↪ V} {x z : V}

/-- Exactly x is freed, and exactly z is newly occupied. -/
structure OneSite (f g : H ↪ V) (x z : V) : Prop where
  lost : Set.range f \ Set.range g = {x}
  gained : Set.range g \ Set.range f = {z}

namespace OneSite

theorem endpoints (E : OneSite f g x z) :
    (x ∈ Set.range f ∧ x ∉ Set.range g) ∧ (z ∈ Set.range g ∧ z ∉ Set.range f) := by
  exact ⟨show x ∈ Set.range f \ Set.range g by rw [E.lost]; exact Set.mem_singleton _,
    show z ∈ Set.range g \ Set.range f by rw [E.gained]; exact Set.mem_singleton _⟩

/-- The added symbol closes the open chain into a cycle. -/
def pad (a : H ↪ V) (v : V) (outside : v ∉ Set.range a) : Option H ↪ V where
  toFun := fun i => i.elim v a
  inj' := by
    rintro (_|i) (_|j) eq
    · rfl
    · exact False.elim (outside ⟨j,eq.symm⟩)
    · exact False.elim (outside ⟨i,eq⟩)
    · exact congrArg some (a.injective eq)

private theorem in_pad (a : H ↪ V) (v w : V) (h : v ∉ Set.range a) :
    w ∈ Set.range (pad a v h) ↔ w=v ∨ w ∈ Set.range a := by
  constructor
  · rintro ⟨_|i,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i,rfl⟩
  · rintro (rfl | ⟨i,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some i,rfl⟩

abbrev before (E : OneSite f g x z) := pad f z E.endpoints.2.2
abbrev after (E : OneSite f g x z) := pad g x E.endpoints.1.2

theorem padded_range (E : OneSite f g x z) : Set.range E.after=Set.range E.before := by
  classical
  ext v
  rw [in_pad,in_pad]
  constructor
  · rintro (rfl | h)
    · exact Or.inr E.endpoints.1.1
    by_cases hf : v ∈ Set.range f
    · exact Or.inr hf
    · exact Or.inl (show v ∈ ({z} : Set V) by rw [← E.gained]; exact ⟨h,hf⟩)
  · rintro (rfl | h)
    · exact Or.inr E.endpoints.2.1
    by_cases hg : v ∈ Set.range g
    · exact Or.inr hg
    · exact Or.inl (show v ∈ ({x} : Set V) by rw [← E.lost]; exact ⟨h,hg⟩)

/-- Its value at i is the unique old label occupying the new site of i. -/
noncomputable def turn (E : OneSite f g x z) : Equiv.Perm (Option H) :=
  (Equiv.ofInjective E.after E.after.injective).trans
    ((Equiv.setCongr E.padded_range).trans (Equiv.ofInjective E.before E.before.injective).symm)

theorem turn_spec (E : OneSite f g x z) (i : Option H) : E.before (E.turn i)=E.after i := by
  change E.before ((Equiv.ofInjective E.before E.before.injective).symm _) = E.after i
  exact Equiv.apply_ofInjective_symm E.before.injective _

abbrev Step (E : OneSite f g x z) (a b : Option H) : Prop := E.turn a=b
abbrev Component (E : OneSite f g x z) := Quotient (EqvGen.Setoid E.Step)
def part (E : OneSite f g x z) (i : Option H) : E.Component := Quotient.mk _ i
abbrev label (E : OneSite f g x z) (i : H) := E.part (some i)
abbrev root (E : OneSite f g x z) := E.part none

theorem part_eq_iff (E : OneSite f g x z) (i j : Option H) :
    E.part i=E.part j ↔ EqvGen E.Step i j :=
  @Quotient.eq _ (EqvGen.Setoid E.Step) i j

theorem shared_part (E : OneSite f g x z) {a b : Option H} (same : E.before a=E.after b) :
    E.part a=E.part b := by
  have t : E.turn b=a := E.before.injective ((E.turn_spec b).trans same.symm)
  exact ((E.part_eq_iff _ _).mpr (EqvGen.rel _ _ t)).symm

theorem open_ends (E : OneSite f g x z) :
    E.turn none≠none ∧ (∀ i, f i=x → E.label i=E.root) ∧ (∀ i, g i=z → E.label i=E.root) := by
  refine ⟨?_,fun i h => E.shared_part (a:=some i) (b:=none) h,
    fun i h => (E.shared_part (a:=none) (b:=some i) h.symm).symm⟩
  intro eq
  have h := E.turn_spec none
  rw [eq] at h
  exact E.endpoints.2.2 ((show z=x from h).symm ▸ E.endpoints.1.1)

/-- Whole-component switching is always injective, independently of the edges. -/
noncomputable def placement (E : OneSite f g x z) (S : Set E.Component) : H ↪ V where
  toFun := mix E.label S f g
  inj' := by
    classical
    intro i j h
    by_cases hi : E.label i∈S <;> by_cases hj : E.label j∈S
    · exact g.injective (by simpa only [mix,if_pos hi,if_pos hj] using h)
    · have s : g i=f j := by simpa only [mix,if_pos hi,if_neg hj] using h
      have eq : E.label j=E.label i := E.shared_part (a:=some j) (b:=some i) s.symm
      exact False.elim (hj (eq.symm ▸ hi))
    · have s : f i=g j := by simpa only [mix,if_neg hi,if_pos hj] using h
      have eq : E.label i=E.label j := E.shared_part (a:=some i) (b:=some j) s
      exact False.elim (hi (eq.symm ▸ hj))
    · exact f.injective (by simpa only [mix,if_neg hi,if_neg hj] using h)

theorem placed (E : OneSite f g x z) (S : Set E.Component) (i : H) :
    E.placement S i = if E.label i∈S then g i else f i := rfl

/-- All choices containing the open chain have exactly the target image. -/
theorem same_range (E : OneSite f g x z) (S : Set E.Component) (keep : E.root∈S) :
    Set.range (E.placement S)=Set.range g := by
  classical
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    rw [placed]
    split_ifs with hi
    · exact ⟨i,rfl⟩
    · by_contra hg
      have eq : f i ∈ ({x} : Set V) := by rw [← E.lost]; exact ⟨⟨i,rfl⟩,hg⟩
      exact hi ((E.open_ends.2.1 i eq).symm ▸ keep)
  · rintro ⟨i,rfl⟩
    by_cases hi : E.label i∈S
    · exact ⟨i,by rw [placed,if_pos hi]⟩
    have present : g i ∈ Set.range f := by
      by_contra hf
      have eq : g i ∈ ({z} : Set V) := by rw [← E.gained]; exact ⟨⟨i,rfl⟩,hf⟩
      exact hi ((E.open_ends.2.2 i eq).symm ▸ keep)
    obtain ⟨j,hj⟩ := present
    have eq : E.label j=E.label i := E.shared_part (a:=some j) (b:=some i) hj
    have skip : E.label j∉S := fun h => hi (eq ▸ h)
    exact ⟨j,by rw [placed,if_neg skip,hj]⟩

theorem fixed_parent (E : OneSite f g x z) (S : Set E.Component) (i : H) (fixed : f i=g i) :
    E.placement S i=g i := by rw [placed,fixed]; simp

theorem same_board [Fintype H] [Fintype V] (E : OneSite f g x z) (R : V → V → Prop)
    (p : L → H) (s : L → Bool) (parents : ∀ l, f (p l)=g (p l)) (S : Set E.Component)
    (keep : E.root∈S) : board R p s (E.placement S)=board R p s g := by
  classical
  have available (a : H ↪ V) (v : V) : v∈free a ↔ v∉Set.range a := by
    simp only [mem_free,Set.mem_range,not_exists]
  have same : free (E.placement S)=free g := by
    ext v
    rw [available,available,E.same_range S keep]
  funext l
  simp only [board,same,E.fixed_parent S (p l) (parents l)]

abbrev required (E : OneSite f g x z) (D : H → H → Prop) (R : V → V → Prop) :=
  reached (Forces D R f g E.label) E.root

/-- Among legal component choices keeping the open chain there is a least one.
Its leaf board equals the target board, down to individual labelled leaf/site assignments. -/
theorem minimal_repair [Fintype H] [Fintype V] (E : OneSite f g x z)
    (D : H → H → Prop) (R : V → V → Prop) (old : Preserves D R f) (new : Preserves D R g)
    (p : L → H) (s : L → Bool) (parents : ∀ l, f (p l)=g (p l)) :
    IsLeast {S : Set E.Component | E.root∈S ∧ Preserves D R (E.placement S)} (E.required D R) ∧
    board R p s (E.placement (E.required D R))=board R p s g := by
  have least := least_legal D R f g old new E.label E.root
  exact ⟨least,E.same_board R p s parents _ least.1.1⟩

end OneSite
end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion
