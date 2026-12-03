import Sumner_Attachment
import Mathlib.Data.Fintype.Sum

namespace SumnerLocal.MixedBrooms.Attachment
open Finset

/-- A uniform threshold in the size of a finite host, with arbitrary marks. -/
def Eventual (i k r s m : ℕ) : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] (R : V → V → Prop), Tournament R →
    N ≤ Fintype.card V → ∀ M : Finset V, m ≤ M.card → ∃ g ∈ M, At R i k r s g

theorem host_bound (i k r s : ℕ) {V : Type} [Fintype V] (R : V → V → Prop)
    (ht : Tournament R) (M : Finset V) (hm : marks r s ≤ M.card)
    (size : marks r s + (r+s+3*starSize i k-1) ≤ Fintype.card V) :
    ∃ g ∈ M, At R i k r s g := by
  classical
  obtain ⟨P,hP,cp⟩ := le_card_iff_exists_subset_card.mp hm
  obtain ⟨g,hg,copy⟩ := sufficient R ht i k r s P Pᶜ disjoint_compl_right
    (by omega) (by rw [card_compl,cp]; omega)
  exact ⟨g,hP hg,copy⟩

namespace Obstruction

-- Circular distances and their two cancellation laws, as in round 13.
private noncomputable def dist {n : ℕ} (u v : Fin n) : ℕ :=
  if u.val < v.val then v.val-u.val else v.val+n-u.val
private theorem dist_pos {n : ℕ} (u v : Fin n) : 0 < dist u v := by
  have := u.isLt; simp only [dist]; split <;> omega
private theorem dist_left {n : ℕ} (v : Fin n) : Function.Injective (fun u => dist u v) := by
  intro u w eq; apply Fin.ext
  have hu := u.isLt; have hw := w.isLt
  simp only [dist] at eq; split at eq <;> split at eq <;> omega
private theorem dist_right {n : ℕ} (u : Fin n) : Function.Injective (dist u) := by
  intro v w eq; apply Fin.ext
  have hv := v.isLt; have hw := w.isLt
  simp only [dist] at eq; split at eq <;> split at eq <;> omega
private theorem circle (d : ℕ) : Tournament (fun u v : Fin (2*d+1) => dist u v ≤ d) := by
  intro u v; simp only [dist,Ne,Fin.ext_iff]
  have hu := u.isLt; have hv := v.isLt; split <;> split <;> omega

private def join {U V : Type} (R : U → U → Prop) (S : V → V → Prop) (x y : U ⊕ V) : Prop :=
  Sum.elim (fun u => Sum.elim (R u) (fun _ => True) y)
    (fun v => Sum.elim (fun _ => False) (S v) y) x

private theorem join_law {U V : Type} {R : U → U → Prop} {S : V → V → Prop}
    (hr : Tournament R) (hs : Tournament S) : Tournament (join R S) := by
  intro x y
  cases x with
  | inl x => cases y with
    | inl y => simpa [join] using hr x y
    | inr y => simp [join]
  | inr x => cases y with
    | inl y => simp [join]
    | inr y => simpa [join] using hs x y

abbrev Host (r s n : ℕ) := Fin (2*r+1) ⊕ (Fin n ⊕ Fin (2*s-1))
noncomputable def edges (r s n : ℕ) : Host r s n → Host r s n → Prop :=
  join (fun u v => dist u v ≤ r) (join (fun u v : Fin n => u < v) (fun u v => dist u v ≤ s-1))

theorem edges_law (r s n : ℕ) : Tournament (edges r s n) := by
  apply join_law (circle r)
  apply join_law
  · intro x y; change x.val < y.val ↔ x ≠ y ∧ ¬ y.val < x.val; rw [Ne,Fin.ext_iff]; omega
  · cases s with
    | zero => intro x; exact Fin.elim0 x
    | succ m =>
      have eq : 2*(m+1)-1 = 2*m+1 := by omega
      simp only [Nat.succ_sub_one]
      rw [eq]
      exact circle m

noncomputable def marked (r s n : ℕ) : Finset (Host r s n) :=
  univ.disjSum ((∅ : Finset (Fin n)).disjSum univ)

theorem marked_card (r s n : ℕ) : (marked r s n).card + 1 = marks r s := by
  simp [marked,marks,card_disjSum]; omega

private theorem capacity {Z : Type} [Fintype Z] {d : ℕ} (weight : Z → ℕ)
    (inj : Function.Injective weight) (bounds : ∀ z, 0 < weight z ∧ weight z ≤ d) :
    Fintype.card Z ≤ d := by
  let slot (z : Z) : Fin d := ⟨weight z - 1, by have := bounds z; omega⟩
  have hs : Function.Injective slot := by
    intro z w eq; apply inj
    have h := congrArg Fin.val eq; change weight z - 1 = weight w - 1 at h
    have := bounds z; have := bounds w; omega
  simpa using Fintype.card_le_of_injective slot hs

/-- The upper regular block has only r incoming slots per mark and the
lower regular block has only s-1 outgoing slots. The middle has arbitrary order. -/
theorem marked_fails (i k r s n : ℕ) (g : Host r s n) (hg : g ∈ marked r s n) :
    ¬ At (edges r s n) i k r s g := by
  classical
  rintro ⟨I,O,ci,co,_,hin,hout,p,_,_,_,hp,_,_,_,_,pg,_⟩
  cases g with
  | inl g =>
    let A := insert p I
    have ca : A.card = r+1 := by rw [show A = insert p I from rfl,card_insert_of_not_mem hp.1,ci]
    have lift (z : {v // v ∈ A}) : ∃ u : Fin (2*r+1), z.val = .inl u ∧ dist u g ≤ r := by
      have edge : edges r s n z.val (.inl g) := by
        rcases mem_insert.mp z.property with eq | h
        · exact eq ▸ pg
        · exact hin _ h
      cases eq : z.val with
      | inl u => rw [eq] at edge; exact ⟨u,rfl,edge⟩
      | inr v => rw [eq] at edge; exact False.elim edge
    choose idx repr bound using lift
    have h := capacity (fun z => dist (idx z) g) (fun z w eq => Subtype.ext
      ((repr z).trans ((congrArg Sum.inl (dist_left g eq)).trans (repr w).symm)))
      (fun z => ⟨dist_pos _ _,bound z⟩)
    rw [Fintype.card_coe,ca] at h; omega
  | inr g =>
    cases g with
    | inl g => simp [marked] at hg
    | inr g =>
      have lift (z : {v // v ∈ O}) :
          ∃ u : Fin (2*s-1), z.val = .inr (.inr u) ∧ dist g u ≤ s-1 := by
        have edge := hout z.val z.property
        cases eq : z.val with
        | inl v => rw [eq] at edge; exact False.elim edge
        | inr v =>
          cases v with
          | inl v => rw [eq] at edge; exact False.elim edge
          | inr u => rw [eq] at edge; exact ⟨u,rfl,edge⟩
      choose idx repr bound using lift
      have h := capacity (fun z => dist g (idx z)) (fun z w eq => Subtype.ext
        ((repr z).trans ((congrArg (fun v => Sum.inr (Sum.inr v)) (dist_right g eq)).trans (repr w).symm)))
        (fun z => ⟨dist_pos _ _,bound z⟩)
      rw [Fintype.card_coe,co] at h
      have := g.isLt; omega

end Obstruction

theorem exact_mark_count (i k r s m : ℕ) : Eventual i k r s m ↔ marks r s ≤ m := by
  constructor
  · rintro ⟨N,h⟩
    by_contra! small
    have card := Obstruction.marked_card r s N
    have size : N ≤ Fintype.card (Obstruction.Host r s N) := by simp [Obstruction.Host]; omega
    obtain ⟨g,hg,atg⟩ := h _ _ (Obstruction.edges_law r s N) size (Obstruction.marked r s N) (by omega)
    exact Obstruction.marked_fails i k r s N g hg atg
  · intro h
    exact ⟨_,fun _ _ R ht size M hm => host_bound i k r s R ht M (le_trans h hm) size⟩

theorem one_leaf (i k m : ℕ) :
    (Eventual i k 1 0 m ↔ 4 ≤ m) ∧ (Eventual i k 0 1 m ↔ 3 ≤ m) :=
  ⟨exact_mark_count i k 1 0 m,exact_mark_count i k 0 1 m⟩

end SumnerLocal.MixedBrooms.Attachment
