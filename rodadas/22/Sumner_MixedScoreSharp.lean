import Sumner_MixedScore

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Sharp
open Finset

private noncomputable def dist {n : ℕ} (u v : Fin n) : ℕ :=
  if u.val < v.val then v.val-u.val else v.val+n-u.val

private theorem pos {n : ℕ} (u v : Fin n) : 0 < dist u v := by
  have := u.isLt; simp only [dist]; split <;> omega

private theorem left {n : ℕ} (v : Fin n) : Function.Injective (fun u => dist u v) := by
  intro u w eq; apply Fin.ext
  have hu := u.isLt; have hw := w.isLt
  simp only [dist] at eq; split at eq <;> split at eq <;> omega

private theorem right {n : ℕ} (u : Fin n) : Function.Injective (dist u) := by
  intro v w eq; apply Fin.ext
  have hv := v.isLt; have hw := w.isLt
  simp only [dist] at eq; split at eq <;> split at eq <;> omega

private theorem circle (i : ℕ) : Tournament (fun x y : Fin (2*i+1) => dist x y ≤ i) := by
  intro x y; simp only [dist,Ne,Fin.ext_iff]
  have := x.isLt; have := y.isLt; split <;> split <;> omega

abbrev Host (a b : ℕ) := Fin (2*a+1) ⊕ Fin (2*b+1)

noncomputable def edge (a b : ℕ) (x y : Host a b) : Prop :=
  Sum.elim (fun i => Sum.elim (fun j => dist i j ≤ a) (fun _ => True) y)
    (fun i => Sum.elim (fun _ => False) (fun j => dist i j ≤ b) y) x

theorem law (a b : ℕ) : Tournament (edge a b) := by
  intro x y
  cases x with
  | inl i => cases y with
             | inl j => simpa [edge] using circle a i j
             | inr j => simp [edge]
  | inr i => cases y with
             | inl j => simp [edge]
             | inr j => simpa [edge] using circle b i j

private theorem cap {V X : Type} (S : Finset V) {d : ℕ} (f : X → ℕ) (incl : X → V)
    (inj : Function.Injective f) (pf : ∀ x, 0 < f x)
    (lift : ∀ z ∈ S, ∃ x, z = incl x ∧ f x ≤ d) : S.card ≤ d := by
  classical
  have pick (z : {x // x ∈ S}) := lift z.val z.property
  choose idx repr bound using pick
  let slot (z : {x // x ∈ S}) : Fin d := ⟨f (idx z)-1,by have := bound z; have := pf (idx z); omega⟩
  have mono : Function.Injective slot := by
    intro z w eq
    have e := congrArg Fin.val eq
    change f (idx z)-1 = f (idx w)-1 at e
    have pz := pf (idx z); have pw := pf (idx w)
    exact Subtype.ext ((repr z).trans ((congrArg incl (inj (by omega))).trans (repr w).symm))
  simpa using Fintype.card_le_of_injective slot mono

/-- At order 2k+2u−2, a regular top tournament dominates a regular bottom
tournament; no vertex has both requested degrees k and u. -/
theorem obstruction (a b : ℕ) : Fintype.card (Host a b) = 2*(a+1)+2*(b+1)-2 ∧
    ∀ v, ¬ (a+1 ≤ (nb (rev (edge a b)) v).card ∧ b+1 ≤ (nb (edge a b) v).card) := by
  constructor
  · simp [Host]; omega
  intro v both
  cases v with
  | inl i =>
    have bound := cap (nb (rev (edge a b)) (.inl i)) (d := a) (fun x => dist x i) Sum.inl
      (left i) (fun x => pos x i) (by
        intro z hz; have h := (mem_nb _ _ _).mp hz
        cases z with
        | inr z => exact False.elim h
        | inl z => exact ⟨z,rfl,h⟩)
    exact (Nat.not_succ_le_self a) (both.1.trans bound)
  | inr i =>
    have bound := cap (nb (edge a b) (.inr i)) (d := b) (dist i) Sum.inr
      (right i) (pos i) (by
        intro z hz; have h := (mem_nb _ _ _).mp hz
        cases z with
        | inl z => exact False.elim h
        | inr z => exact ⟨z,rfl,h⟩)
    exact (Nat.not_succ_le_self b) (both.2.trans bound)

def Selection (k u s N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (R : V → V → Prop), Tournament R →
    ∀ M : Finset V, s ≤ M.card → N ≤ Fintype.card V →
      ∃ w ∈ M, ∃ v, R w v ∧ k ≤ (nb (rev R) v).card ∧ u ≤ (nb R v).card

/-- Sharp in the ambient order for this number of marks; no optimality in
the number of marks, or in the order for the full tree, is asserted. -/
theorem exact_window (k u N : ℕ) (hk : 7 ≤ k) (hu : 1 ≤ u) :
    Selection k u ((k-2)+(2*u-1)) N ↔ 2*k+2*u-1 ≤ N := by
  constructor
  · intro h
    by_contra! small
    obtain ⟨cnt,impossible⟩ := obstruction (k-1) (u-1)
    have ek : k-1+1=k := by omega
    have eu : u-1+1=u := by omega
    rw [ek,eu] at cnt impossible
    obtain ⟨_,_,v,_,hi,ho⟩ := h _ (edge (k-1) (u-1)) (law _ _) univ
      (by rw [card_univ,cnt]; omega) (by omega)
    exact impossible v ⟨hi,ho⟩
  · intro h V _ R ht M hm hn
    exact two_sided R ht M u (by omega) (fewer k hk) hm (by omega)

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Sharp
