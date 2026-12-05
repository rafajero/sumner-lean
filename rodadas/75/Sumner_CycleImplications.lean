import Mathlib.Logic.Relation
import Mathlib.Order.Bounds.Basic

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion
open Relation
open scoped Classical
variable {H V C : Type}

/-- Each selected component uses its new images throughout. -/
noncomputable def mix (block : H → C) (S : Set C) (f g : H → V) (i : H) : V :=
  if block i ∈ S then g i else f i

def Preserves (D : H → H → Prop) (R : V → V → Prop) (f : H → V) : Prop :=
  ∀ i j, D i j → R (f i) (f j)

/-- An actual directed edge rules out selecting a while leaving b old.
Both possible orders of its endpoints are included. -/
def Forces (D : H → H → Prop) (R : V → V → Prop) (f g : H → V)
    (block : H → C) (a b : C) : Prop :=
  a ≠ b ∧ ∃ i j, D i j ∧
    ((block i=a ∧ block j=b ∧ ¬R (g i) (f j)) ∨
     (block j=a ∧ block i=b ∧ ¬R (f i) (g j)))

def Closed (r : C → C → Prop) (S : Set C) : Prop :=
  ∀ ⦃a b⦄, a ∈ S → r a b → b ∈ S

/-- The mixed states preserving every core edge are exactly the closed choices. -/
theorem legal_iff_closed (D : H → H → Prop) (R : V → V → Prop) (f g : H → V)
    (old : Preserves D R f) (new : Preserves D R g) (block : H → C) (S : Set C) :
    Preserves D R (mix block S f g) ↔ Closed (Forces D R f g block) S := by
  classical
  constructor
  · intro ok a b ha force
    by_contra hb
    obtain ⟨_,i,j,arc,h | h⟩ := force
    · obtain ⟨hia,hjb,miss⟩ := h
      exact miss (by simpa only [mix,hia,hjb,if_pos ha,if_neg hb] using ok i j arc)
    · obtain ⟨hja,hib,miss⟩ := h
      exact miss (by simpa only [mix,hja,hib,if_pos ha,if_neg hb] using ok i j arc)
  · intro closed i j arc
    by_cases hi : block i ∈ S <;> by_cases hj : block j ∈ S
    · simpa only [mix,if_pos hi,if_pos hj] using new i j arc
    · simp only [mix,if_pos hi,if_neg hj]
      by_contra miss
      exact hj (closed hi ⟨fun e => hj (e ▸ hi),i,j,arc,Or.inl ⟨rfl,rfl,miss⟩⟩)
    · simp only [mix,if_neg hi,if_pos hj]
      by_contra miss
      exact hi (closed hj ⟨fun e => hi (e ▸ hj),i,j,arc,Or.inr ⟨rfl,rfl,miss⟩⟩)
    · simpa only [mix,if_neg hi,if_neg hj] using old i j arc

def reached (r : C → C → Prop) (root : C) : Set C := ReflTransGen r root

theorem least_closed (r : C → C → Prop) (root : C) :
    IsLeast {S : Set C | root ∈ S ∧ Closed r S} (reached r root) := by
  refine ⟨⟨ReflTransGen.refl,fun _ _ h e => ReflTransGen.tail h e⟩,?_⟩
  intro S h a walk
  induction walk with
  | refl => exact h.1
  | tail _ e ih => exact h.2 ih e

theorem least_legal (D : H → H → Prop) (R : V → V → Prop) (f g : H → V)
    (old : Preserves D R f) (new : Preserves D R g) (block : H → C) (root : C) :
    IsLeast {S : Set C | root ∈ S ∧ Preserves D R (mix block S f g)}
      (reached (Forces D R f g block) root) := by
  simpa only [legal_iff_closed D R f g old new] using least_closed (Forces D R f g block) root

theorem unavoidable_iff (D : H → H → Prop) (R : V → V → Prop) (f g : H → V)
    (old : Preserves D R f) (new : Preserves D R g) (block : H → C) (root c : C) :
    c ∈ reached (Forces D R f g block) root ↔
    ∀ S : Set C, root ∈ S → Preserves D R (mix block S f g) → c ∈ S := by
  have m := least_legal D R f g old new block root
  exact ⟨fun hc _ h ok => m.2 ⟨h,ok⟩ hc,fun h => h _ m.1.1 m.1.2⟩

/-- Testing just the edges leaving the open component decides whether it can be used alone. -/
theorem alone_iff (D : H → H → Prop) (R : V → V → Prop) (f g : H → V)
    (old : Preserves D R f) (new : Preserves D R g) (block : H → C) (root : C) :
    Preserves D R (mix block {root} f g) ↔ ∀ c, ¬ Forces D R f g block root c := by
  rw [legal_iff_closed D R f g old new]
  constructor
  · intro closed c force
    have eq : c=root := closed (Set.mem_singleton root) force
    exact force.1 eq.symm
  · intro h a b ha force
    have eq : a=root := ha
    exact False.elim (h b (eq ▸ force))

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion
