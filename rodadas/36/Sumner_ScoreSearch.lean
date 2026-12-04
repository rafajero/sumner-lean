import Sumner_PivotScores

namespace SumnerLocal.ThreeArmBounds.Pivot
open Finset MixedBrooms SinkExtension
open scoped BigOperators

/-- Search for a sorted sequence of allowed scores. 'j' vertices have
already contributed a sum of 's', and 'lower' is the smallest next score. -/
def search (M : ℕ) (allowed : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, s => decide (2*s=M*(M-1))
  | r+1, lower, j, s => allowed.any (fun z =>
      decide (lower ≤ z ∧ (j+1)*j ≤ 2*(s+z)) && search M allowed r z (j+1) (s+z))

/-- Every admissible degree vector taking values in 'allowed' gives a
successful search branch. No sufficiency direction of Landau is needed. -/
theorem search_of_admissible {M : ℕ} (d : Fin M → ℕ) (law : Admissible d)
    (allowed : List ℕ) (permits : ∀ i, d i ∈ allowed) : search M allowed M 0 0 0 = true := by
  classical
  let rel := fun x y : Fin M => d x ≤ d y
  letI : IsTotal (Fin M) rel := ⟨fun x y => Nat.le_total _ _⟩
  letI : IsTrans (Fin M) rel := ⟨fun _ _ _ h k => h.trans k⟩
  have walk (L : List (Fin M)) (sorted : L.Pairwise rel) (nd : L.Nodup)
      (S : Finset (Fin M)) (lower : ℕ) (low : ∀ i ∈ L, lower ≤ d i)
      (apart : ∀ i ∈ L, i ∉ S) (covers : ∀ i, i ∈ S ∨ i ∈ L) :
      search M allowed L.length lower S.card (∑ i ∈ S, d i) = true := by
    induction L generalizing S lower with
    | nil =>
      have eq : S=univ := eq_univ_of_forall (fun i => (covers i).resolve_right (List.not_mem_nil i))
      subst S
      simpa [search] using law.total
    | cons a t ih =>
      obtain ⟨first,ordered⟩ := List.pairwise_cons.mp sorted
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
      have fresh := apart a (List.mem_cons_self _ _)
      have inc := law.subset (insert a S)
      rw [card_insert_of_not_mem fresh,sum_insert fresh,Nat.add_sub_cancel] at inc
      have next := ih ordered tail (insert a S) (d a) first
        (by
          intro i hi h
          rcases mem_insert.mp h with rfl|old
          · exact absent hi
          · exact apart i (List.mem_cons_of_mem _ hi) old)
        (by
          intro i
          rcases covers i with old|rest
          · exact Or.inl (mem_insert_of_mem old)
          · rcases List.mem_cons.mp rest with rfl|hit
            · exact Or.inl (mem_insert_self _ _)
            · exact Or.inr hit)
      rw [card_insert_of_not_mem fresh,sum_insert fresh,Nat.add_comm (d a)] at next
      simp only [List.length_cons,search,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨d a,permits a,⟨low a (List.mem_cons_self _ _),by simpa [Nat.add_comm (d a)] using inc⟩,next⟩
  let L := (univ : Finset (Fin M)).toList
  have perm := List.perm_insertionSort rel L
  have nd : (L.insertionSort rel).Nodup := perm.nodup_iff.mpr (nodup_toList _)
  have allIn (i : Fin M) : i ∈ L.insertionSort rel := perm.mem_iff.mpr (mem_toList.mpr (mem_univ i))
  have length : (L.insertionSort rel).length=M := by
    rw [perm.length_eq]; simp [L]
  have done := walk _ (List.sorted_insertionSort rel L) nd ∅ 0
    (fun _ _ => Nat.zero_le _) (by simp) (fun i => Or.inr (allIn i))
  simpa only [length,card_empty,sum_empty] using done

/-- An evaluation to false plus local, already proved pivot certificates
establishes universality of the original target. 'allowed' may overapproximate
the complement of the chosen intervals. -/
theorem by_search {X K : Type} {T : X → X → Prop} (P : K → Rule T) (M : ℕ)
    (allowed : List ℕ) (impossible : search M allowed M 0 0 0=false)
    (available : ∀ z : Fin M, z.val ∈ allowed ∨ ∃ k, (P k).outgoing ≤ z.val ∧
      z.val+(P k).incoming < M) : Universal T M := by
  apply union P M
  intro d h
  by_contra missing
  have stays (i : Fin M) : d i ∈ allowed := by
    rcases available ⟨d i,h.bounded i⟩ with yes|⟨k,ok⟩
    · exact yes
    · exact False.elim (missing ⟨i,k,ok⟩)
  have yes := search_of_admissible d h allowed stays
  rw [impossible] at yes
  contradiction

end SumnerLocal.ThreeArmBounds.Pivot
