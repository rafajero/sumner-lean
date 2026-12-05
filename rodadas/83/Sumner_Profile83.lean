import Sumner_Family83

namespace SumnerLocal.ThreeArmBounds.Pivot.Family83
open Finset
set_option maxHeartbeats 24000000
set_option maxRecDepth 50000

noncomputable def inDeg (v : Fin 21) := (univ.filter (fun x => tree 2 x v)).card
noncomputable def outDeg (v : Fin 21) := (univ.filter (tree 2 v)).card
noncomputable def leaves : ℕ := (univ.filter (fun v : Fin 21 => (univ.filter (adj 2 v)).card=1)).card

theorem counts : leaves=12 ∧ 10≤21 ∧ 4<leaves ∧ 21+4≤3*leaves ∧ 5≤21-leaves ∧ 2*21-2=40 := by decide
theorem oriented : ∀ i j, tree 2 i j → ¬tree 2 j i := by decide
theorem connected (x : Fin 21) : Steps (adj 2) x 0 (depth 0 x.val) :=
  (shortest (adj 2) 0 (fun i => depth 0 i.val) (metrics.2.2 0).1 (metrics.2.2 0).2.1 (metrics.2.2 0).2.2 x).1

private theorem prior_unique : ∀ i j k : Fin 21, j≤i → k≤i → adj 2 i j → adj 2 i k → j=k := by decide

theorem acyclic (S : Finset (Fin 21)) (h : S.Nonempty) :
    ∃ i∈S, ∀ j∈S, ∀ k∈S, adj 2 i j → adj 2 i k → j=k :=
  ⟨S.max' h,S.max'_mem h,fun j hj k hk => prior_unique _ j k (S.le_max' j hj) (S.le_max' k hk)⟩

private theorem close_spine : ∀ x y : Fin 21, adj 2 x y →
    site x.val≤site y.val+1 ∧ site y.val≤site x.val+1 := by decide

private theorem from_first (u : Fin 4 → Fin 21)
    (conn : ∀ i : Fin 4, i.val≠0 → ∃ j : Fin 4, j.val<i.val ∧ adj 2 (u j) (u i)) (i : Fin 4) :
    site (u i).val≤site (u 0).val+i.val ∧ site (u 0).val≤site (u i).val+i.val := by
  have bound (k : ℕ) : ∀ v : Fin 4, v.val=k →
      site (u v).val≤site (u 0).val+k ∧ site (u 0).val≤site (u v).val+k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v eq
      by_cases zero : v.val=0
      · have e : v=0 := Fin.ext zero
        subst v; simp at eq; subst k; simp
      · obtain ⟨j,lt,edge⟩ := conn v zero
        have prior := ih j.val (by omega) j rfl
        have step := close_spine _ _ edge
        omega
  exact bound _ i rfl

/-- Even the two degree clauses alone force both endpoints into the proposed heart. -/
theorem no_heart_four :
    ¬∃ u : Fin 4 → Fin 21,
      (∀ i : Fin 4, i.val≠0 → ∃ j : Fin 4, j.val<i.val ∧ adj 2 (u j) (u i)) ∧
      ∃ A : Finset (Fin 21), (∀ x ∈ A, inDeg x=1) ∧
        (∀ y, (∀ i, y≠u i) → y∉A → outDeg y=1) := by
  rintro ⟨u,conn,A,inside,outside⟩
  have forced (v : Fin 21) (di : inDeg v≠1) (do' : outDeg v≠1) : ∃ i,u i=v := by
    by_contra! miss
    by_cases mem : v∈A
    · exact di (inside v mem)
    · exact do' (outside v (fun i => (miss i).symm) mem)
  obtain ⟨i,hi⟩ := forced 0 (by decide) (by decide)
  obtain ⟨j,hj⟩ := forced 8 (by decide) (by decide)
  have a := (from_first u conn i).2
  have b := (from_first u conn j).1
  rw [hi] at a
  rw [hj] at b
  change site (u 0).val≤0+i.val at a
  change 8≤site (u 0).val+j.val at b
  omega

end SumnerLocal.ThreeArmBounds.Pivot.Family83
