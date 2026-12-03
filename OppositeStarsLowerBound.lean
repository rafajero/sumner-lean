import OppositeStars

namespace SumnerLocal
open Finset
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

omit [Fintype α] [Fintype β] [DecidableEq α] in
/-- If b₀ is a sink of the right block and beats the entire left block, it must
be the right centre. Its leaves then exhaust the right block. -/
theorem sink_obstruction (A : α → α → Prop) (B : β → β → Prop)
    (b₀ : β) (hA : ∀ a, ∃ i, i ≠ a ∧ ¬ A a i)
    (hsink : ∀ j, j ≠ b₀ → ¬ B b₀ j) :
    ¬ Packs A B (fun _ b => b ≠ b₀) := by
  rintro ⟨a,b,L,R,_,hbR,hcard,hleft,hlin,hrout,hright⟩
  have h₀ : b₀ ∉ R := fun hmem => hrout b₀ hmem rfl
  have heq : b = b₀ := by
    by_contra h
    exact hsink b h (hright b₀ (Ne.symm h) h₀)
  subst b
  have hempty : L = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => hlin i hi rfl)
  obtain ⟨i,hi,hmiss⟩ := hA a
  exact hmiss (hleft i hi (by simp [hempty]))

/-- Exactly one orientation on distinct vertices, and no loops. -/
def TournamentLaw (A : α → α → Prop) : Prop :=
  ∀ i j, A i j ↔ i ≠ j ∧ ¬ A j i

def topTriangle {r : ℕ} (i j : Fin r) : Prop :=
  (i.val < j.val ∧ ¬ (i.val = 0 ∧ j.val = 2)) ∨ (i.val = 2 ∧ j.val = 0)

instance {r : ℕ} : DecidableRel (@topTriangle r) := fun i j => by
  unfold topTriangle
  infer_instance

theorem top_law (r : ℕ) : TournamentLaw (@topTriangle r) := by
  intro i j
  simp only [topTriangle, ne_eq, Fin.ext_iff]
  omega

theorem top_no_source {r : ℕ} (hr : 3 ≤ r) (a : Fin r) :
    ∃ i, i ≠ a ∧ ¬ topTriangle a i := by
  by_cases h0 : a.val = 0
  · refine ⟨⟨2, by omega⟩, ?_⟩
    simp [Fin.ext_iff, topTriangle,h0]
  by_cases h2 : a.val = 2
  · refine ⟨⟨1, by omega⟩, ?_⟩
    simp [Fin.ext_iff, topTriangle,h2]
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simp [Fin.ext_iff,topTriangle,Ne.symm h0,h2]

/-- A tournament pair on each order r attaining one fewer favourable arc
than the uniform sufficient threshold, yet admitting no packing. -/
theorem dense_pair_sharp (r : ℕ) (hr : 3 ≤ r) :
    ∃ (A B C : Fin r → Fin r → Prop) (_ : DecidableRel C),
      TournamentLaw A ∧ TournamentLaw B ∧
      (univ.filter (fun p : Fin r × Fin r => C p.1 p.2)).card = r*r-r ∧ ¬ Packs A B C := by
  let last : Fin r := ⟨r-1,by omega⟩
  let C (_ : Fin r) (b : Fin r) := b ≠ last
  refine ⟨topTriangle, (· < ·), C, fun _ _ => inferInstanceAs (Decidable (_ ≠ _)),
    top_law _, ?_, ?_, ?_⟩
  · intro i j
    simp only [ne_eq, Fin.ext_iff,Fin.lt_def]
    omega
  · change (univ.filter (fun p : Fin r × Fin r => p.2 ≠ last)).card = _
    rw [← univ_product_univ, filter_product_right (fun b : Fin r => b ≠ last), card_product, filter_ne']
    simp [card_erase_of_mem, Nat.mul_sub]
  · apply sink_obstruction topTriangle (· < ·) last (top_no_source hr)
    intro j _
    change ¬ r-1 < j.val
    omega


end SumnerLocal

#print axioms SumnerLocal.dense_pair_sharp
