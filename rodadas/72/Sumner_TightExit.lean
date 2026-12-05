import Sumner_MatchingLoss
import Mathlib.Data.Fintype.Option

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange
open Finset
open scoped Classical

/-- Add a row for the unplaced core vertex. When none of its possible sites
can coexist with a fixed matchable collection of leaves, one Hall-tight set
of those leaves contains *all* candidate sites in its neighbourhood. -/
theorem tight_set {I V : Type} [Fintype I] (t : I → Finset V) (E : Finset V)
    (initial : ∃ v : I ↪ V, ∀ i, v i ∈ t i)
    (blocked : ¬∃ z ∈ E, ∃ v : I ↪ V, ∀ i, v i ∈ drop t z i) :
    ∃ J : Finset I, (J.biUnion t).card=J.card ∧ E ⊆ J.biUnion t := by
  classical
  obtain ⟨v,ok⟩ := initial
  have hall : ∀ J : Finset I, J.card ≤ (J.biUnion t).card :=
    (all_card_le_biUnion_card_iff_existsInjective' t).mpr ⟨v,v.injective,ok⟩
  let rows : Option I → Finset V := fun i => i.elim E t
  have impossible : ¬∀ A : Finset (Option I), A.card ≤ (A.biUnion rows).card := by
    intro h
    obtain ⟨g,inj,good⟩ := (all_card_le_biUnion_card_iff_existsInjective' rows).mp h
    apply blocked
    refine ⟨g none,good none,⟨fun i => g (some i),fun _ _ eq => Option.some.inj (inj eq)⟩,?_⟩
    exact fun i => (mem_drop _ _ _ _).mpr ⟨fun eq => Option.noConfusion (inj eq),good (some i)⟩
  push_neg at impossible
  obtain ⟨A,defect⟩ := impossible
  let J := eraseNone A
  have sub : J.biUnion t ⊆ A.biUnion rows := by
    intro x hx; obtain ⟨i,hi,ok⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨some i,mem_eraseNone.mp hi,ok⟩
  have present : none ∈ A := by
    by_contra absent
    have eq : J.map Function.Embedding.some = A := (map_some_eraseNone A).trans (erase_eq_of_not_mem absent)
    have card := congrArg Finset.card eq
    rw [card_map] at card
    have := hall J
    have := card_le_card sub
    omega
  have rep : insertNone J=A := (insertNone_eraseNone A).trans (insert_eq_of_mem present)
  have size := congrArg Finset.card rep
  rw [card_insertNone] at size
  have lower := hall J
  have upper := card_le_card sub
  have same : J.biUnion t=A.biUnion rows := eq_of_subset_of_card_le sub (by omega)
  refine ⟨J,by omega,?_⟩
  rw [same]
  exact fun _ hz => mem_biUnion.mpr ⟨none,present,hz⟩

/-- Necessary and sufficient test in the one-unit critical case. A tight
set is taken in a chosen (m+1)-matching. To rule out *every* improvement,
the condition has to hold for every matchable choice of m+1 distinct leaves. -/
theorem all_exits_blocked_iff {L V : Type} [Fintype L] (t : L → Finset V) (E : Finset V) (m : ℕ) :
    (∀ z ∈ E, rank (drop t z) ≤ m) ↔
      ∀ (idx : Fin (m+1) ↪ L), (∃ v : Fin (m+1) ↪ V, ∀ j, v j ∈ t (idx j)) →
        ∃ J : Finset (Fin (m+1)), (J.biUnion (fun j => t (idx j))).card=J.card ∧
          E ⊆ J.biUnion (fun j => t (idx j)) := by
  classical
  constructor
  · intro blocked idx initial
    apply tight_set (fun j => t (idx j)) E initial
    rintro ⟨z,hz,v,ok⟩
    have h := (matches_iff (drop t z) _).mp ⟨idx,v,ok⟩
    have := blocked z hz
    omega
  · intro cuts z hz
    by_contra! higher
    obtain ⟨idx,v,ok⟩ := (matches_iff _ (m+1)).mpr higher
    have orig (j) := ((mem_drop _ _ _ _).mp (ok j)).2
    obtain ⟨J,tight,cover⟩ := cuts idx ⟨v,orig⟩
    let N := J.biUnion (fun j => t (idx j))
    have sub : J.map v ⊆ N.erase z := by
      intro x hx; obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
      exact mem_erase.mpr ⟨((mem_drop _ _ _ _).mp (ok j)).1,mem_biUnion.mpr ⟨j,hj,orig j⟩⟩
    have bound := card_le_card sub
    have hit : z ∈ N := cover hz
    rw [card_map,card_erase_of_mem hit] at bound
    have positive := card_pos.mpr (show N.Nonempty from ⟨z,hit⟩)
    change N.card=J.card at tight
    omega

/-- A convenient upper certificate for partial matchings: each leaf outside
the exceptional set is confined to W. -/
theorem cover_bound {L V : Type} [Fintype L] (t : L → Finset V) (exceptional : Finset L)
    (W : Finset V) (limited : ∀ i, i ∉ exceptional → t i ⊆ W) :
    rank t ≤ W.card+exceptional.card := by
  classical
  obtain ⟨idx,v,ok⟩ := realizes t
  let index := (univ : Finset (Fin (rank t))).filter (fun j => idx j ∈ exceptional)
  let rest := (univ : Finset (Fin (rank t))) \ index
  have e : index.map idx ⊆ exceptional := by
    intro x hx; obtain ⟨j,hj,rfl⟩ := mem_map.mp hx; exact (mem_filter.mp hj).2
  have w : rest.map v ⊆ W := by
    intro x hx; obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
    apply limited (idx j) _ (ok j)
    exact fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have a := card_le_card e
  have b := card_le_card w
  have split : rest.card + index.card = rank t := by
    have := card_sdiff_add_card_eq_card (show index ⊆ univ from subset_univ _)
    simpa [rest] using this
  rw [card_map] at a b
  omega

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange
