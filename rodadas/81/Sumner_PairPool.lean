import Sumner_TerminalPair

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TerminalPair
open Finset
open scoped Classical
variable {H L V : Type} [Fintype H] [Fintype L] [Fintype V]

/-- All constraints at the neighbour except its edge with the terminal parent. -/
def Ready (D : H → H → Prop) (R : V → V → Prop) (f : H ↪ V) (q r : H) (y : V) :=
  Room f q r y ∧ (∀ j, j≠q → j≠r → D r j → R y (f j)) ∧
    (∀ i, i≠q → i≠r → D i r → R (f i) y)

theorem exit_iff (D : H → H → Prop) (R : V → V → Prop) (f : H ↪ V) {q r : H}
    (qr : q≠r) {z : V} (room : Room f q r z) (y : V) :
    y∈exits D R f q r z ↔ Ready D R f q r y ∧ z≠y ∧ (D r q → R y z) ∧ (D q r → R z y) := by
  rw [mem_exits,Gap.CanClose,room_after f qr room]
  constructor
  · rintro ⟨⟨free,diff⟩,out,inn⟩
    exact ⟨⟨free,fun j jq jr h => (fixed_site f room jq jr) ▸ out j jr h,
      fun i iq ir h => (fixed_site f room iq ir) ▸ inn i ir h⟩,diff,
      fun h => (parent_site f q r z) ▸ out q qr h,
      fun h => (parent_site f q r z) ▸ inn q qr h⟩
  · rintro ⟨⟨free,out,inn⟩,diff,rq,qr'⟩
    refine ⟨⟨free,diff⟩,?_,?_⟩
    · intro j jr h
      by_cases e : j=q
      · subst j; rw [parent_site]; exact rq h
      · rw [fixed_site f room e jr]; exact out j e jr h
    · intro i ir h
      by_cases e : i=q
      · subst i; rw [parent_site]; exact qr' h
      · rw [fixed_site f room e ir]; exact inn i e ir h

/-- Among 2c+2 mutually eligible sites a vertex sees at least c+1 neighbour choices
of the required orientation. Only forced columns lying inside this pool count. -/
theorem pool_gain (D : H → H → Prop) (R : V → V → Prop) (ht : MixedBrooms.Tournament R)
    (p : L → H) (s : L → Bool) (f : H ↪ V) {q r : H} (qr : q≠r)
    (terminal : ∀ i, D q i ∨ D i q → i=r) (irr : ∀ i, ¬D i i)
    (body : Legal D R f) (bare : ∀ l, p l≠r) (asym : ¬D q r ∨ ¬D r q)
    (Z : Finset V) (ready : ∀ z∈Z, Ready D R f q r z) (k c : ℕ) (many : 2*c+1<Z.card)
    (high : ∀ z∈Z, k≤rank ((gap f q r z).options R p s))
    (bound : ∀ z∈Z, rank ((gap f q r z).options R p s)=k →
      ((CriticalColumns.forced ((gap f q r z).options R p s)) ∩ Z).card≤c) :
    ∃ z∈Z, Reaches D R p s f q r z k := by
  classical
  have law (x y : V) : R y x ↔ x≠y ∧ ¬R x y := by simpa only [ne_comm] using ht y x
  have pick (T : V → V → Prop) (ht' : MixedBrooms.Tournament T)
      (fits : ∀ y z, T y z → (D r q → R y z) ∧ (D q r → R z y)) : ∃ z∈Z, Reaches D R p s f q r z k := by
    obtain ⟨z,hz,degree,_⟩ := MixedBrooms.Attachment.degrees_on T ht' Z (c+1) 0 (by omega)
    let Y := Z.filter (fun y => T y z)
    let t := (gap f q r z).options R p s
    change c+1≤Y.card at degree
    have each {y} (h : y∈Y) : y∈exits D R f q r z := by
      obtain ⟨hy,arc⟩ := mem_filter.mp h
      exact (exit_iff D R f qr (ready z hz).1 y).mpr
        ⟨ready y hy,Ne.symm ((ht' y z).mp arc).1,fits y z arc⟩
    refine ⟨z,hz,(leafless_iff D R p s f qr terminal irr body bare (ready z hz).1 k).mpr ⟨high z hz,?_⟩⟩
    by_cases extra : k<rank t
    · obtain ⟨y,hy⟩ := card_pos.mp (show 0<Y.card by omega)
      exact ⟨y,each hy,Or.inl extra⟩
    · have eq : rank t=k := Nat.le_antisymm (Nat.le_of_not_gt extra) (high z hz)
      have small := bound z hz eq
      by_contra! fail
      have sub : Y⊆CriticalColumns.forced t ∩ Z := fun y hy =>
        mem_inter.mpr ⟨(fail y (each hy)).2,(mem_filter.mp hy).1⟩
      have conflict := (card_le_card sub).trans small
      omega
  rcases asym with no|no
  · exact pick R ht (fun _ _ a => ⟨fun _ => a,fun h => False.elim (no h)⟩)
  · exact pick (fun x y => R y x) law (fun _ _ a => ⟨fun h => False.elim (no h),fun _ => a⟩)

/-- The universal cap c=k yields a sufficient pool size of 2k+2. -/
theorem pool_gain_of_size (D : H → H → Prop) (R : V → V → Prop) (ht : MixedBrooms.Tournament R)
    (p : L → H) (s : L → Bool) (f : H ↪ V) {q r : H} (qr : q≠r)
    (terminal : ∀ i, D q i ∨ D i q → i=r) (irr : ∀ i, ¬D i i)
    (body : Legal D R f) (bare : ∀ l, p l≠r) (asym : ¬D q r ∨ ¬D r q)
    (Z : Finset V) (ready : ∀ z∈Z, Ready D R f q r z) (k : ℕ) (many : 2*k+1<Z.card)
    (high : ∀ z∈Z, k≤rank ((gap f q r z).options R p s)) :
    ∃ z∈Z, Reaches D R p s f q r z k :=
  pool_gain D R ht p s f qr terminal irr body bare asym Z ready k k many high (fun _ _ eq =>
    ((card_le_card (inter_subset_left _ _)).trans (CriticalColumns.forced_card _)).trans_eq eq)

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TerminalPair
