import Sumner_MixedCentre
import Mathlib.Data.Fintype.Option

/-! Obstruction: duplicate one vertex of a regular tournament and, when k>0,
put a second regular tournament of order 2k-1 below it. -/
namespace SumnerLocal.MixedBrooms.MixedCentre.Sharp
open Finset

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

abbrev Top (i : ℕ) := Option (Fin (2*i+1))
abbrev Host (i k : ℕ) := Top i ⊕ Fin (2*k-1)
private noncomputable def label {i : ℕ} (x : Top i) : Fin (2*i+1) := x.getD 0
private def top (i : ℕ) (x y : Top i) : Prop :=
  dist (label x) (label y) ≤ i ∨ (x = none ∧ y = some 0)
private theorem top_law (i : ℕ) : Tournament (top i) := by
  intro x y
  have loop : ¬ dist (0 : Fin (2*i+1)) 0 ≤ i :=
    fun h => ((circle i 0 0).mp h).1 rfl
  cases x with
  | none =>
    cases y with
    | none => simp [top,label,loop]
    | some y =>
      by_cases e : y = 0
      · subst y; simp [top,label,loop]
      · simpa [top,label,e,Ne.symm e] using circle i 0 y
  | some x =>
    cases y with
    | none =>
      by_cases e : x = 0
      · subst x; simp [top,label,loop]
      · simpa [top,label,e,Ne.symm e] using circle i x 0
    | some y => simpa [top,label] using circle i x y

noncomputable def joined (i k : ℕ) (x y : Host i k) : Prop :=
  Sum.elim (fun u => Sum.elim (top i u) (fun _ => True) y)
    (fun u => Sum.elim (fun _ => False) (fun v => dist u v ≤ k-1) y) x

theorem host_order (i k : ℕ) : Fintype.card (Host i k) = 2*i+2+(2*k-1) := by
  simp [Host,Top]

theorem joined_tournament (i k : ℕ) : Tournament (joined i k) := by
  have lower : Tournament (fun x y : Fin (2*k-1) => dist x y ≤ k-1) := by
    cases k with
    | zero => intro x; exact Fin.elim0 x
    | succ m =>
      have eq : 2*(m+1)-1 = 2*m+1 := by omega
      simp only [Nat.succ_sub_one]
      rw [eq]
      exact circle m
  intro x y
  cases x with
  | inl x =>
    cases y with
    | inl y => simpa [joined] using top_law i x y
    | inr y => simp [joined]
  | inr x =>
    cases y with
    | inl y => simp [joined]
    | inr y => simpa [joined] using lower x y

private theorem label_unique {i : ℕ} {g x y : Top i} (twin : g = none ∨ g = some 0)
    (xg : x ≠ g) (yg : y ≠ g) (eq : label x = label y) : x = y := by
  cases x <;> cases y <;> rcases twin with rfl | rfl <;> simp_all [label]

private theorem upper_edge {i : ℕ} {g x y : Top i} (twin : g = none ∨ g = some 0)
    (xg : x ≠ g) (yg : y ≠ g) (edge : top i x y) : dist (label x) (label y) ≤ i := by
  rcases edge with h | ⟨rfl,rfl⟩
  · exact h
  · rcases twin with e | e
    · exact False.elim (xg e.symm)
    · exact False.elim (yg e.symm)

/-- Both duplicates are impossible choices for g. Removing either one restores
the regular upper tournament, which has at most i predecessors at each centre. -/
theorem twins_fail (i k : ℕ) (g : Top i) (twin : g = none ∨ g = some 0) :
    ¬ At (joined i k) i k (fun _ => True) (.inl g) := by
  classical
  rintro ⟨p,c,I,O,_,_,_,cg,pc,pg,ci,co,hin,hout⟩
  cases c with
  | inl c =>
    let A := insert p I
    have pi : p ∉ I := fun h => (hin p h).2.1 rfl
    have card : A.card = i+1 := by rw [show A = insert p I from rfl,card_insert_of_not_mem pi,ci]
    have pgne := ((joined_tournament i k _ _).mp pg).1
    have cne : c ≠ g := fun e => cg (congrArg Sum.inl e)
    have lift (z : {z // z ∈ A}) : ∃ u : Top i, z.val = .inl u ∧ u ≠ g ∧
        dist (label u) (label c) ≤ i := by
      have data : z.val ≠ .inl g ∧ joined i k z.val (.inl c) := by
        rcases mem_insert.mp z.property with eq | h
        · rw [eq]; exact ⟨pgne,pc⟩
        · exact (hin _ h).2.2
      cases eq : z.val with
      | inr w => rw [eq] at data; exact False.elim data.2
      | inl u =>
        rw [eq] at data
        have une : u ≠ g := fun e => data.1 (congrArg Sum.inl e)
        exact ⟨u,rfl,une,upper_edge twin une cne data.2⟩
    choose idx repr ne bound using lift
    let slot (z : {z // z ∈ A}) : Fin i :=
      ⟨dist (label (idx z)) (label c)-1, by have := dist_pos (label (idx z)) (label c); have := bound z; omega⟩
    have inj : Function.Injective slot := by
      intro z w eq; have d := congrArg Fin.val eq
      change dist (label (idx z)) (label c)-1 = dist (label (idx w)) (label c)-1 at d
      have hz := dist_pos (label (idx z)) (label c); have hw := dist_pos (label (idx w)) (label c)
      have deq : dist (label (idx z)) (label c) = dist (label (idx w)) (label c) := by omega
      have same := label_unique twin (ne z) (ne w) (dist_left (label c) deq)
      exact Subtype.ext ((repr z).trans ((congrArg Sum.inl same).trans (repr w).symm))
    have h := Fintype.card_le_of_injective slot inj
    rw [Fintype.card_coe,Fintype.card_fin,card] at h; omega
  | inr c =>
    have lift (z : {z // z ∈ O}) : ∃ u : Fin (2*k-1), z.val = .inr u ∧ dist c u ≤ k-1 := by
      have edge := (hout z.val z.property).2.2
      cases eq : z.val with
      | inl u => rw [eq] at edge; exact False.elim edge
      | inr u => rw [eq] at edge; exact ⟨u,rfl,edge⟩
    choose idx repr bound using lift
    let slot (z : {z // z ∈ O}) : Fin (k-1) :=
      ⟨dist c (idx z)-1,by have := dist_pos c (idx z); have := bound z; omega⟩
    have inj : Function.Injective slot := by
      intro z w eq; have d := congrArg Fin.val eq
      change dist c (idx z)-1 = dist c (idx w)-1 at d
      have hz := dist_pos c (idx z); have hw := dist_pos c (idx w)
      have same : idx z = idx w := dist_right c (by omega)
      exact Subtype.ext ((repr z).trans ((congrArg Sum.inr same).trans (repr w).symm))
    have h := Fintype.card_le_of_injective slot inj
    rw [Fintype.card_coe,Fintype.card_fin,co] at h
    have := c.isLt
    omega

def PairGuarantee (i k N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (R : V → V → Prop), Tournament R → N ≤ Fintype.card V →
    ∀ a b : V, a ≠ b → At R i k (fun _ => True) a ∨ At R i k (fun _ => True) b

theorem exact_threshold (i k N : ℕ) (pos : 0 < i) :
    PairGuarantee i k N ↔ 2*i+3+(2*k-1) ≤ N := by
  constructor
  · intro claim
    by_contra h
    have size : N ≤ Fintype.card (Host i k) := by rw [host_order]; omega
    have ne : (Sum.inl none : Host i k) ≠ .inl (some 0) := by simp
    exact (claim _ (joined i k) (joined_tournament i k) size _ _ ne).elim
      (twins_fail i k none (Or.inl rfl)) (twins_fail i k (some 0) (Or.inr rfl))
  · intro h V _ R ht size a b ne
    exact all_but_one R ht i k pos (le_trans h size) a b ne

theorem two_in_one_out (N : ℕ) : PairGuarantee 2 1 N ↔ 8 ≤ N := by
  simpa using exact_threshold 2 1 N (by decide)

end SumnerLocal.MixedBrooms.MixedCentre.Sharp
