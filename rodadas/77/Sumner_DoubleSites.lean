import Sumner_DoubleHall

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17
open Finset Sites
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000

private noncomputable def room : Finset (Fin 32) := {9,10,11}
private noncomputable def rest : Finset (Fin 8) := {2,3,4,7}

private theorem critical {l : Fin 8} {v : Fin 32} (hl : l∉rest) (h : v∈old l) : v∈room :=
  (by decide : ∀ i : Fin 8, i∉rest → ∀ w : Fin 32, ((∀ j, start j≠w) ∧ Sees i w) → w∈room)
    l hl v ((old_mem _ _).mp h)

/-- The only movable origin that improves the matching in isolation is 4. -/
theorem useful_mobile (q : Fin 9) (mobile : q∉pinSet) :
    rank old < rank (releaseSite old (start q) (fun l => Sees l (start q))) ↔ q=4 := by
  constructor
  · intro gain
    by_contra other
    have bound := cover_bound (releaseSite old (start q) (fun l => Sees l (start q))) rest room (by
      intro l hl v h
      rcases (mem_releaseSite _ _ _ _ _).mp h with prev|⟨rfl,seen⟩
      · exact critical hl prev
      · exact False.elim ((by decide : ∀ j : Fin 9, j∉pinSet → j≠4 →
          ∀ i : Fin 8, i∉rest → ¬Sees i (start j)) q mobile other l hl seen))
    rw [initial_rank] at gain
    have n : room.card+rest.card=7 := by decide
    omega
  · rintro rfl
    let loc : Fin 8 ↪ Fin 32 :=
      ⟨fun i => ([4,9,13,14,15,10,11,16] : List (Fin 32)).get! i.val,by decide⟩
    have low : Matches (releaseSite old (start 4) (fun l => Sees l (start 4))) 8 := by
      refine ⟨Function.Embedding.refl _,loc,fun i => (mem_releaseSite _ _ _ _ _).mpr ?_⟩
      have v := (by decide : ∀ j : Fin 8, ((∀ k, start k≠loc j) ∧ Sees j (loc j)) ∨
        loc j=start 4 ∧ Sees j (start 4)) i
      exact v.imp (fun h => (old_mem _ _).mpr h) id
    exact initial_rank ▸ (matches_iff _ _).mp low

/-- Occupying an old free site preserves the old matching rank exactly at 12..31. -/
theorem dispensable (z : Fin 32) (outside : 9≤z.val) : rank (drop old z)=rank old ↔ 12≤z.val := by
  constructor
  · intro keep
    by_contra! small
    have bound := cover_bound (drop old z) rest (room.erase z) (by
      intro l hl v edge
      obtain ⟨ne,h⟩ := (mem_drop _ _ _ _).mp edge
      exact mem_erase.mpr ⟨ne,critical hl h⟩)
    have n := (by decide : ∀ w : Fin 32, 9≤w.val → w.val<12 → (room.erase w).card+rest.card=6)
      z outside small
    rw [keep,initial_rank,n] at bound
    omega
  · intro hz
    apply le_antisymm (delete_bounds old z).2
    rw [initial_rank]
    apply (matches_iff _ _).mp
    let leaves : Fin 7 ↪ Fin 8 := ⟨fun i => ([0,2,3,4,5,6,7] : List (Fin 8)).get! i.val,by decide⟩
    let used : Fin 7 ↪ Fin 32 := ⟨fun i => ([9,13,14,15,10,11,16] : List (Fin 32)).get! i.val,by decide⟩
    let pick (w : Fin 32) := used.trans (Equiv.swap (12 : Fin 32) w).toEmbedding
    have ok : ∀ w : Fin 32, 12≤w.val → ∀ i : Fin 7,
        pick w i≠w ∧ (∀ k,start k≠pick w i) ∧ Sees (leaves i) (pick w i) := by decide
    exact ⟨leaves,pick z,fun j => (mem_drop _ _ _ _).mpr ⟨(ok z hz j).1,(old_mem _ _).mpr (ok z hz j).2⟩⟩

/-- All twenty pairs passing the leaf test are geometrically realizable by the
two compulsory transpositions. -/
theorem movable_shortlist (q : Fin 9) (z : Fin 32) (mobile : q∉pinSet) (hz : 9≤z.val) :
    rank old < rank (drop (releaseSite old (start q) (fun l => Sees l (start q))) z) ↔
      q=4 ∧ 12≤z.val := by
  have closed (l : Fin 8) : start q∉old l := fun h => ((old_mem _ _).mp h).1 q rfl
  have diff := (by decide : ∀ i : Fin 9, ∀ w : Fin 32, 9≤w.val → start i≠w) q z hz
  rw [gain_iff_independent old _ _ _ closed diff,useful_mobile q mobile,dispensable z hz]

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17
