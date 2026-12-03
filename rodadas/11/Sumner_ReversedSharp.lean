import Sumner_ReversedSpine

/-! Sharpness of the 2t+3 local pair threshold for every positive t. -/
namespace SumnerLocal.MixedBrooms.ReversedSpine.Sharp
open Finset

/-- Clockwise distance, with a full turn from a vertex to itself. -/
private noncomputable def dist {k : ℕ} (u v : Fin (2*k+1)) : ℕ :=
  if u.val < v.val then v.val-u.val else v.val+(2*k+1)-u.val

private theorem dist_pos {k : ℕ} (u v : Fin (2*k+1)) : 0 < dist u v := by
  have := u.isLt
  simp only [dist]; split <;> omega

private theorem dist_inj {k : ℕ} (u : Fin (2*k+1)) :
    Function.Injective (dist u) := by
  intro v w eq
  apply Fin.ext
  have hv := v.isLt
  have hw := w.isLt
  simp only [dist] at eq
  split at eq <;> split at eq <;> omega

private theorem circle_law (k : ℕ) : Tournament (fun u v : Fin (2*k+1) => dist u v ≤ k) := by
  intro u v
  simp only [dist,Ne,Fin.ext_iff]
  have hu := u.isLt
  have hv := v.isLt
  split <;> split <;> omega

abbrev Host (k : ℕ) := Fin 3 ⊕ Fin (2*k+1)

/-- A directed triangle dominates a cyclic tournament on 2k+1 vertices. -/
noncomputable def joined (k : ℕ) (u v : Host k) : Prop :=
  Sum.elim
    (fun a => Sum.elim (fun b => (a.val+1)%3 = b.val) (fun _ => True) v)
    (fun a => Sum.elim (fun _ => False) (fun b => dist a b ≤ k) v) u

theorem host_order (k : ℕ) : Fintype.card (Host k) = 2*(k+1)+2 := by
  simp [Host]; omega

theorem joined_tournament (k : ℕ) : Tournament (joined k) := by
  have cyc : Tournament (fun a b : Fin 3 => (a.val+1)%3 = b.val) := by
    unfold Tournament; decide
  intro u v
  cases u with
  | inl a =>
    cases v with
    | inl b => simpa [joined] using cyc a b
    | inr b => simp [joined]
  | inr a =>
    cases v with
    | inl b => simp [joined]
    | inr b => simpa [joined] using circle_law k a b

/-- The top triangle supplies three impossible endpoints. Thus 2t+2
vertices do not suffice for the pair theorem, with t=k+1. -/
theorem upper_triangle_fails (k : ℕ) (g : Fin 3) :
    ¬ At (joined k) (k+1) (fun _ => True) (.inl g) := by
  classical
  rintro ⟨_,p,c,_,_,nd,pc,pg,L,cl,leaves⟩
  cases p with
  | inr _ => exact pg
  | inl p =>
    cases c with
    | inl c =>
      have eq : c = g := Fin.ext (pc.symm.trans pg)
      subst c
      simp [List.nodup_cons] at nd
    | inr c =>
      have low (z : {z // z ∈ L}) : ∃ j : Fin (2*k+1), z.val = .inr j ∧ dist c j ≤ k := by
        have edge := (leaves z.val z.property).2.2.2.2
        cases eq : z.val with
        | inl i => rw [eq] at edge; exact False.elim edge
        | inr j => rw [eq] at edge; exact ⟨j,rfl,edge⟩
      choose idx repr bound using low
      let slot (z : {z // z ∈ L}) : Fin k :=
        ⟨dist c (idx z)-1,by have := dist_pos c (idx z); have := bound z; omega⟩
      have inj : Function.Injective slot := by
        intro z w eq
        have h := congrArg Fin.val eq
        change dist c (idx z)-1 = dist c (idx w)-1 at h
        have hz := dist_pos c (idx z)
        have hw := dist_pos c (idx w)
        have same : idx z = idx w := dist_inj c (by omega)
        exact Subtype.ext ((repr z).trans ((congrArg Sum.inr same).trans (repr w).symm))
      have impossible := Fintype.card_le_of_injective slot inj
      rw [Fintype.card_coe,Fintype.card_fin,cl] at impossible
      omega

end SumnerLocal.MixedBrooms.ReversedSpine.Sharp
