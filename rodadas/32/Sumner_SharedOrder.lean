import Sumner_SharedParents

namespace SumnerLocal.ThreeArmBounds.SignedTree
open Finset MixedBrooms
open scoped Classical BigOperators

/-- Total size of the components with demand strictly below t. -/
noncomputable def smaller (T : SignedTree) (t : ℕ) (L : List T.Heads) :=
  (L.map (fun h => if T.demand h < t then Fintype.card (T.Part h) else 0)).sum

private theorem smaller_cons (T : SignedTree) (t) (a : T.Heads) (L : List T.Heads) :
    T.smaller t (a::L)=(if T.demand a<t then Fintype.card (T.Part a) else 0)+T.smaller t L := by
  simp only [smaller,List.map_cons,List.sum_cons]

private theorem smaller_eq (T : SignedTree) (s : T.Source) (t) (L : List T.Heads)
    (nd : L.Nodup) (low : ∀ h ∈ L, T.demand h < t) :
    T.smaller t L=(T.members s L).card := by
  induction L with
  | nil => simp [smaller,members]
  | cons a L ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [T.members_cons_card s a L fresh,T.smaller_cons]
    exact congrArg₂ Nat.add (if_pos (low a (List.mem_cons_self _ _)))
      (ih rest (fun h m => low h (List.mem_cons_of_mem _ m)))

private theorem smaller_le (T : SignedTree) (s : T.Source) (t) (L : List T.Heads)
    (nd : L.Nodup) : T.smaller t L ≤ (T.members s L).card := by
  induction L with
  | nil => simp [smaller]
  | cons a L ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [T.members_cons_card s a L fresh,T.smaller_cons]
    apply Nat.add_le_add _ (ih rest)
    split <;> omega

/-- In any feasible order consider the last component of demand at least t.
Every remaining position from a different component then has demand below t. -/
theorem threshold_necessary (T : SignedTree) (s : T.Source) (t b : ℕ) (L : List T.Heads)
    (nd : L.Nodup) (fits : T.reserve s L ≤ b) (large : ∃ h ∈ L, t ≤ T.demand h) :
    t ≤ T.smaller t L + b := by
  induction L with
  | nil => simp at large
  | cons a L ih =>
    obtain ⟨_,distinct⟩ := List.nodup_cons.mp nd
    have both := max_le_iff.mp fits
    rw [T.smaller_cons]
    by_cases inTail : ∃ h ∈ L, t ≤ T.demand h
    · have lower := ih distinct both.2 inTail
      omega
    · have low : ∀ h ∈ L, T.demand h<t := fun h m => Nat.lt_of_not_ge (fun big => inTail ⟨h,m,big⟩)
      have first : t ≤ T.demand a := by
        obtain ⟨h,m,big⟩ := large
        rcases List.mem_cons.mp m with eq | old
        · exact eq ▸ big
        · exact False.elim (inTail ⟨h,old,big⟩)
      rw [T.smaller_eq s t L distinct low]
      omega

/-- A nonincreasing-demand order attains every one of the threshold lower bounds. -/
theorem threshold_sufficient (T : SignedTree) (s : T.Source) (b : ℕ) (L : List T.Heads)
    (nd : L.Nodup) (ordered : L.Pairwise (fun a c => T.demand c ≤ T.demand a))
    (enough : ∀ h ∈ L, T.demand h ≤ T.smaller (T.demand h) L+b) : T.reserve s L ≤ b := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons a L ih =>
    obtain ⟨_,distinct⟩ := List.nodup_cons.mp nd
    obtain ⟨earlier,sorted⟩ := List.pairwise_cons.mp ordered
    apply max_le
    · have bound := enough a (List.mem_cons_self _ _)
      have lower := T.smaller_le s (T.demand a) L distinct
      rw [T.smaller_cons] at bound
      rw [if_neg (Nat.lt_irrefl _)] at bound
      omega
    · apply ih distinct sorted
      intro h m
      have bound := enough h (List.mem_cons_of_mem _ m)
      rw [T.smaller_cons] at bound
      rwa [if_neg (Nat.not_lt_of_ge (earlier h m)),Nat.zero_add] at bound

namespace Order
variable {T : SignedTree}

/-- One optimal schedule, with arbitrary tie breaking inherited from the finite enumeration. -/
noncomputable def byDemand (T : SignedTree) : T.Order := by
  classical
  let base := ofTree T
  let r := fun a b : T.Heads => T.demand b ≤ T.demand a
  exact ⟨fun k => (base.lists k).insertionSort r,fun k =>
    (List.perm_insertionSort r _).nodup_iff.mpr (base.distinct k),
    fun h k => (List.perm_insertionSort r _).mem_iff.trans (base.mem h k)⟩

theorem byDemand_sorted (T : SignedTree) (k : Option T.X) :
    ((byDemand T).lists k).Pairwise (fun a b => T.demand b ≤ T.demand a) := by
  classical
  let r := fun a b : T.Heads => T.demand b ≤ T.demand a
  letI : IsTotal T.Heads r := ⟨fun a b => Nat.le_total (T.demand b) (T.demand a)⟩
  letI : IsTrans T.Heads r := ⟨fun _ _ _ h₁ h₂ => h₂.trans h₁⟩
  exact List.sorted_insertionSort r ((ofTree T).lists k)

/-- Minimization over all orders at a common father is exact. -/
theorem best_at_parent (o : Order T) (s : T.Source) (k : Option T.X) :
    T.reserve s ((byDemand T).lists k) ≤ T.reserve s (o.lists k) := by
  let best := byDemand T
  have perm : (best.lists k).Perm (o.lists k) :=
    (List.perm_ext_iff_of_nodup (best.distinct k) (o.distinct k)).mpr
      (fun h => (best.mem h k).trans (o.mem h k).symm)
  apply T.threshold_sufficient s _ _ (best.distinct k) (byDemand_sorted T k)
  intro h m
  have eq : T.smaller (T.demand h) (best.lists k)=T.smaller (T.demand h) (o.lists k) :=
    (perm.map _).sum_eq
  rw [eq]
  exact T.threshold_necessary s _ _ _ (o.distinct k) (le_refl _) ⟨h,perm.mem_iff.mp m,le_refl _⟩

theorem best_total (o : Order T) (s : T.Source) : (byDemand T).total s ≤ o.total s :=
  sum_le_sum (fun k _ => o.best_at_parent s k)

/-- If all non-path components are forks at one father (two terminals
each), three forward-support vertices suffice, however many forks occur. -/
theorem one_shared_dummy (o : Order T) (s : T.Source) (k : Option T.X)
    (forks : ∀ h ∈ o.lists k, T.demand h ≤ 1)
    (paths : ∀ l, l ≠ k → ∀ h ∈ o.lists l, T.demand h=0)
    (n2 : 2 ≤ Fintype.card T.X) (three : 3 ≤ T.supports.card)
    {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (room : 2*Fintype.card T.X-2 ≤ Fintype.card V) :
    ∃ f : T.X ↪ V, ∀ u v, T.Arc u v → R (f u) (f v) := by
  classical
  apply o.at_sumner s n2 _ R ht room
  have eq : o.total s = T.reserve s (o.lists k) := by
    apply sum_eq_single k
    · intro l _ ne
      exact Nat.eq_zero_of_le_zero (T.reserve_le s _ 0 (fun h m => (paths l ne h m).le))
    · simp
  rw [eq]
  have one := T.reserve_le s _ 1 forks
  omega

end Order
end SumnerLocal.ThreeArmBounds.SignedTree
