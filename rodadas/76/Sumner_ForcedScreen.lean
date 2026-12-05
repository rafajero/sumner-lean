import Sumner_ForcedCycle13

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13
open Finset Sites
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def six : Fin 6 ↪ Fin 7 :=
  ⟨fun i => ([0,2,3,4,5,6] : List (Fin 7)).get! i.val,by decide⟩
private def places (q : Fin 6) (l : Fin 7) : Fin 24 :=
  let row : List (Fin 24) := if q=4 then [4,6,10,11,7,8,12] else [6,7,10,11,start q,8,12]
  row.get! l.val

private noncomputable def roomFor (K : Finset (Fin 7)) : Finset (Fin 24) :=
  univ.filter (fun w => 6≤w.val ∧ ∃ i∈K, Sees i w)

private theorem room_eq (K : Finset (Fin 7)) : K.biUnion old=roomFor K := by
  classical
  ext w
  rw [mem_biUnion,roomFor,mem_filter]
  have outside := (by decide : ∀ v : Fin 24, (∀ j, start j≠v) ↔ 6≤v.val) w
  constructor
  · rintro ⟨i,hi,h⟩
    have op := (old_mem _ _).mp h
    exact ⟨mem_univ _,outside.mp op.1,i,hi,op.2⟩
  · rintro ⟨_,hv,i,hi,edge⟩
    exact ⟨i,hi,(old_mem _ _).mpr ⟨outside.mpr hv,edge⟩⟩

/-- The only deficient set consists of the two outgoing leaves of each of parents
0 and 5. Each individual parent meets Hall in the initial placement. -/
theorem only_deficient_set (K : Finset (Fin 7)) :
    (K.biUnion old).card < K.card ↔ K={0,1,4,5} := by
  rw [room_eq]
  exact (by decide : ∀ S : Finset (Fin 7), (roomFor S).card < S.card ↔ S={0,1,4,5}) K

/-- The old rank increases on releasing 0, 2 or 4. Only 4 is movable when parents
are fixed. The first two entries illustrate why the mobility filter is necessary. -/
theorem useful_origins (q : Fin 6) :
    rank old < rank (releaseSite old (start q) (fun l => Sees l (start q))) ↔
    q=0 ∨ q=2 ∨ q=4 := by
  let t := releaseSite old (start q) (fun l => Sees l (start q))
  constructor
  · intro gain
    by_contra wrong
    let rest : Finset (Fin 7) := {2,3,6}
    let only : Finset (Fin 24) := {6,7,8}
    have hi := cover_bound t rest only (by
      intro l hl v hv
      rcases (mem_releaseSite _ _ _ _ _).mp hv with h | ⟨rfl,h⟩
      · exact (by decide : ∀ i : Fin 7, i∉rest → ∀ w : Fin 24,
            ((∀ j, start j≠w) ∧ Sees i w) → w∈only) l hl v ((old_mem _ _).mp h)
      · exact (by decide : ∀ j : Fin 6, ¬(j=0 ∨ j=2 ∨ j=4) → ∀ i : Fin 7, i∉rest →
            Sees i (start j) → start j ∈ only) q wrong l hl h)
    have sz : only.card + rest.card=6 := by decide
    exact (not_lt_of_ge (hi.trans_eq sz)) (initial_rank ▸ gain)
  · intro good
    have distinct : ∀ j : Fin 6, (j=0 ∨ j=2 ∨ j=4) → Function.Injective (places j) := by decide
    have match7 : Matches t 7 := by
      refine ⟨Function.Embedding.refl _,⟨places q,distinct q good⟩,fun j =>
        (mem_releaseSite _ _ _ _ _).mpr ?_⟩
      have data : ∀ k : Fin 6, (k=0 ∨ k=2 ∨ k=4) → ∀ i : Fin 7,
          ((∀ j, start j ≠ places k i) ∧ Sees i (places k i)) ∨
          places k i=start k ∧ Sees i (start k) := by decide
      exact (data q good j).imp (fun h => (old_mem _ _).mpr h) id
    rw [initial_rank]
    exact (matches_iff _ _).mp match7

/-- Exactly the fifteen exits from 9 through 23 can be taken without reducing
the original matching rank. -/
theorem dispensable_exits (z : Fin 24) (outside : 6≤z.val) :
    rank (drop old z)=rank old ↔ 9≤z.val := by
  constructor
  · intro keep
    by_contra! small
    let rest : Finset (Fin 7) := {2,3,6}
    let pool : Finset (Fin 24) := {6,7,8}
    have hi := cover_bound (drop old z) rest (pool.erase z) (by
      intro l hl v edge
      obtain ⟨ne,oldEdge⟩ := (mem_drop _ _ _ _).mp edge
      exact mem_erase.mpr ⟨ne,(by decide : ∀ i : Fin 7, i∉rest → ∀ w : Fin 24,
        ((∀ j, start j≠w) ∧ Sees i w) → w∈pool) l hl v ((old_mem _ _).mp oldEdge)⟩)
    have sz := (by decide : ∀ w : Fin 24, 6≤w.val → w.val<9 →
        (pool.erase w).card + rest.card=5) z outside small
    rw [keep,initial_rank,sz] at hi
    omega
  · intro hz
    apply le_antisymm (delete_bounds old z).2
    rw [initial_rank]
    apply (matches_iff _ _).mp
    let oldSix : Fin 6 ↪ Fin 24 :=
      ⟨fun i => ([6,10,11,7,8,12] : List (Fin 24)).get! i.val,by decide⟩
    let into (w : Fin 24) := oldSix.trans (Equiv.swap (9 : Fin 24) w).toEmbedding
    have ok : ∀ w : Fin 24, 9≤w.val → ∀ i : Fin 6,
        into w i≠w ∧ (∀ k, start k ≠ into w i) ∧ Sees (six i) (into w i) := by decide
    exact ⟨six,into z,fun j => (mem_drop _ _ _ _).mpr
      ⟨(ok z hz j).1,(old_mem _ _).mpr (ok z hz j).2⟩⟩

/-- The independent rank tests give the precise list before imposing mobility. -/
theorem shortlist (q : Fin 6) (z : Fin 24) (outside : 6≤z.val) :
    rank old < rank (drop (releaseSite old (start q) (fun l => Sees l (start q))) z) ↔
    (q=0 ∨ q=2 ∨ q=4) ∧ 9≤z.val := by
  have closed (l : Fin 7) : start q ∉ old l := fun h => ((old_mem _ _).mp h).1 q rfl
  have ne : start q ≠ z := (by decide : ∀ i : Fin 6, ∀ w : Fin 24, 6≤w.val → start i≠w) q z outside
  rw [gain_iff_independent old _ _ _ closed ne,useful_origins,dispensable_exits z outside]

/-- After fixing the parent images, precisely fifteen pairs survive the leaf test. -/
theorem movable_shortlist (q : Fin 6) (z : Fin 24) (outside : 6≤z.val)
    (movable : ∀ l, parent l≠q) :
    rank old < rank (drop (releaseSite old (start q) (fun l => Sees l (start q))) z) ↔
    q=4 ∧ 9≤z.val := by
  rw [shortlist q z outside]
  have no0 : q≠0 := fun h => movable 0 h.symm
  have no2 : q≠2 := fun h => movable 3 h.symm
  simp only [no0,no2,false_or]

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13
