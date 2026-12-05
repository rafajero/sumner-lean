import Sumner_LeafHall

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange
open Finset SinkExtension
open scoped Classical

/-- Distinct selected leaves occupy distinct allowed sites. Both maps are retained. -/
def Matches {L V : Type} (t : L → Finset V) (k : ℕ) : Prop :=
  ∃ i : Fin k ↪ L, ∃ v : Fin k ↪ V, ∀ j, v j ∈ t (i j)

theorem zero_matches {L V : Type} (t : L → Finset V) : Matches t 0 := by
  let empty (X : Type) : Fin 0 ↪ X := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  exact ⟨empty L,empty V,fun j => j.elim0⟩

theorem restrict_matches {L V : Type} {t : L → Finset V} {k m : ℕ}
    (h : k ≤ m) (rest : Matches t m) : Matches t k := by
  obtain ⟨i,v,ok⟩ := rest
  let sub := Fin.castLEEmb h
  exact ⟨sub.trans i,sub.trans v,fun j => ok (sub j)⟩

noncomputable def rank {L V : Type} [Fintype L] (t : L → Finset V) : ℕ := by
  classical exact Nat.findGreatest (Matches t) (Fintype.card L)

theorem realizes {L V : Type} [Fintype L] (t : L → Finset V) : Matches t (rank t) := by
  classical exact Nat.findGreatest_spec (Nat.zero_le _) (zero_matches t)

theorem matches_iff {L V : Type} [Fintype L] (t : L → Finset V) (k : ℕ) :
    Matches t k ↔ k ≤ rank t := by
  classical
  constructor
  · rintro ⟨i,v,ok⟩
    apply Nat.le_findGreatest _ ⟨i,v,ok⟩
    simpa using Fintype.card_le_of_embedding i
  · exact fun h => restrict_matches h (realizes t)

noncomputable def drop {L V : Type} (t : L → Finset V) (z : V) (i : L) : Finset V :=
  (t i).erase z

theorem mem_drop {L V : Type} (t : L → Finset V) (z v : V) (i : L) :
    v ∈ drop t z i ↔ v ≠ z ∧ v ∈ t i := by classical exact mem_erase

/-- An explicit matching with k+1 leaves loses at most one leaf at z. -/
theorem delete_from_match {L V : Type} (t : L → Finset V) (z : V) (k : ℕ)
    (h : Matches t (k+1)) : Matches (drop t z) k := by
  classical
  obtain ⟨i,v,ok⟩ := h
  let j : Fin (k+1) := if used : ∃ u, v u=z then used.choose else Fin.last k
  have only (u) (hu : v u=z) : u=j := by
    have taken : ∃ j, v j=z := ⟨u,hu⟩
    dsimp [j]; rw [dif_pos taken]; exact v.injective (hu.trans taken.choose_spec.symm)
  let S := (univ : Finset (Fin (k+1))).erase j
  have sz : S.card=k := by simp [S]
  let sub := labels S sz
  refine ⟨sub.trans i,sub.trans v,fun a => (mem_drop _ _ _ _).mpr ⟨?_,ok (sub a)⟩⟩
  exact fun eq => (mem_erase.mp (labels_mem S sz a)).1 (only _ eq)

/-- A compatible destination costs zero or one irrespective of the number of leaves. -/
theorem delete_bounds {L V : Type} [Fintype L] (t : L → Finset V) (z : V) :
    rank t ≤ rank (drop t z)+1 ∧ rank (drop t z) ≤ rank t := by
  constructor
  · cases h : rank t with
    | zero => omega
    | succ k =>
      have before : Matches t (k+1) := h ▸ realizes t
      have after := (matches_iff _ _).mp (delete_from_match t z k before)
      omega
  · obtain ⟨i,v,ok⟩ := realizes (drop t z)
    exact (matches_iff _ _).mp ⟨i,v,fun j => ((mem_drop _ _ _ _).mp (ok j)).2⟩

theorem retain_iff {L V : Type} [Fintype L] (t : L → Finset V) (z : V) (k : ℕ) :
    k ≤ rank (drop t z) ↔ ∃ i : Fin k ↪ L, ∃ v : Fin k ↪ V,
      (∀ j, v j ∈ t (i j)) ∧ ∀ j, v j ≠ z := by
  rw [← matches_iff]
  constructor
  · rintro ⟨i,v,ok⟩
    exact ⟨i,v,fun j => ((mem_drop _ _ _ _).mp (ok j)).2,
      fun j => ((mem_drop _ _ _ _).mp (ok j)).1⟩
  · rintro ⟨i,v,ok,avoids⟩
    exact ⟨i,v,fun j => (mem_drop _ _ _ _).mpr ⟨avoids j,ok j⟩⟩

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange
