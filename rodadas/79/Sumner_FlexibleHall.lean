import Sumner_FixedSlot

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.FixedSlot
open Finset
variable {I V : Type}

/-- An equal-sized block with all of its rows confined to Y occupies every
site of Y in any saturating assignment. -/
theorem saturated_image (F : Finset I) (Y : Finset V) (h : I ↪ V)
    (limited : ∀ i ∈ F, h i ∈ Y) (tight : F.card = Y.card) : F.map h = Y := by
  classical
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
    exact limited i hi
  · rw [card_map,tight]

/-- Peel an equal-sized block while retaining a prescribed leaf outside it.
The block must itself be matchable. Every remaining row loses the whole of Y. -/
theorem tight_pin_iff (t : I → Finset V) (F : Finset I) (Y : Finset V)
    (limited : ∀ i ∈ F, t i ⊆ Y) (tight : F.card=Y.card)
    (l : {i : I // i ∉ F}) (x : V) :
    Uses t l.1 x ↔ Fits (fun i : ↥F => t i.1) ∧
      Uses (fun j : {i : I // i ∉ F} => Blocks.avoid t Y j.1) l x := by
  classical
  constructor
  · rintro ⟨h,ok,slot⟩
    have full := saturated_image F Y h (fun i hi => limited i hi (ok i)) tight
    refine ⟨⟨(Function.Embedding.subtype _).trans h,fun j => ok j⟩,
      ⟨(Function.Embedding.subtype _).trans h,?_,slot⟩⟩
    intro j
    apply mem_sdiff.mpr
    refine ⟨ok j,?_⟩
    intro member
    obtain ⟨i,hi,eq⟩ := mem_map.mp (full.symm ▸ member)
    have same : i=j.1 := h.injective eq
    exact j.2 (same ▸ hi)
  · rintro ⟨⟨a,aok⟩,⟨b,bok,bslot⟩⟩
    let f (i : I) := if hi : i∈F then a ⟨i,hi⟩ else b ⟨i,hi⟩
    have apart (i : ↥F) (j : {k : I // k∉F}) : a i≠b j := by
      intro eq
      exact (mem_sdiff.mp (bok j)).2 (eq ▸ limited _ i.2 (aok i))
    have inj : Function.Injective f := by
      intro i j eq
      by_cases hi : i∈F <;> by_cases hj : j∈F
      · have same : (⟨i,hi⟩ : ↥F)=⟨j,hj⟩ := a.injective (by simpa only [f,dif_pos hi,dif_pos hj] using eq)
        exact congrArg Subtype.val same
      · exact False.elim (apart ⟨i,hi⟩ ⟨j,hj⟩ (by simpa only [f,dif_pos hi,dif_neg hj] using eq))
      · exact False.elim (apart ⟨j,hj⟩ ⟨i,hi⟩ (by simpa only [f,dif_neg hi,dif_pos hj] using eq.symm))
      · have same : (⟨i,hi⟩ : {k : I // k∉F})=⟨j,hj⟩ := b.injective (by simpa only [f,dif_neg hi,dif_neg hj] using eq)
        exact congrArg Subtype.val same
    refine ⟨⟨f,inj⟩,?_,by simpa only [f,Function.Embedding.coeFn_mk,dif_neg l.2] using bslot⟩
    intro i
    by_cases hi : i∈F
    · simpa only [f,Function.Embedding.coeFn_mk,dif_pos hi] using aok ⟨i,hi⟩
    · simpa only [f,Function.Embedding.coeFn_mk,dif_neg hi] using (mem_sdiff.mp (bok ⟨i,hi⟩)).1

/-- Rows in P require the first pool, rows in M require the second,
and every other row accepts their union. The three
capacities are the complete list of Hall inequalities. -/
theorem flexible_iff [Fintype I] (t : I → Finset V) (P M : Finset I) (A B : Finset V)
    [DecidableEq V]
    (pos : ∀ i ∈ P, t i = A) (neg : ∀ i ∈ M, t i = B)
    (flex : ∀ i, i ∉ P → i ∉ M → t i = A ∪ B) :
    Fits t ↔ P.card ≤ A.card ∧ M.card ≤ B.card ∧ Fintype.card I ≤ (A ∪ B).card := by
  classical
  have allIn (i) : t i ⊆ A ∪ B := by
    by_cases p : i ∈ P
    · rw [pos i p]; exact subset_union_left _ _
    by_cases m : i ∈ M
    · rw [neg i m]; exact subset_union_right _ _
    rw [flex i p m]
  constructor
  · rintro ⟨h,ok⟩
    have bound (F : Finset I) (Y : Finset V) (lim : ∀ i ∈ F, h i ∈ Y) : F.card ≤ Y.card := by
      have sub : F.map h ⊆ Y := by
        intro v hv
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
        exact lim i hi
      simpa only [card_map] using card_le_card sub
    refine ⟨bound P A (fun i hi => pos i hi ▸ ok i),bound M B (fun i hi => neg i hi ▸ ok i),?_⟩
    simpa only [card_univ] using bound univ (A ∪ B) (fun i _ => allIn i (ok i))
  · rintro ⟨a,b,total⟩
    suffices hall : ∀ J : Finset I, J.card ≤ (J.biUnion t).card by
      obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
      exact ⟨⟨f,inj⟩,ok⟩
    intro J
    have incl {i} (hi : i ∈ J) : t i ⊆ J.biUnion t := fun v hv => mem_biUnion.mpr ⟨i,hi,hv⟩
    have whole (sub : A ∪ B ⊆ J.biUnion t) : J.card ≤ (J.biUnion t).card :=
      (card_le_univ J).trans (total.trans (card_le_card sub))
    by_cases full : ∃ i ∈ J, i ∉ P ∧ i ∉ M
    · obtain ⟨i,hi,hp,hm⟩ := full
      exact whole (flex i hp hm ▸ incl hi)
    by_cases plus : ∃ i ∈ J, i ∈ P
    · obtain ⟨i,hi,hp⟩ := plus
      have ha : A ⊆ J.biUnion t := pos i hp ▸ incl hi
      by_cases minus : ∃ j ∈ J, j ∈ M
      · obtain ⟨j,hj,hm⟩ := minus
        exact whole (union_subset ha (neg j hm ▸ incl hj))
      have sub : J ⊆ P := fun j hj => by
        by_contra no
        exact full ⟨j,hj,no,fun inM => minus ⟨j,hj,inM⟩⟩
      exact (card_le_card sub).trans (a.trans (card_le_card ha))
    · by_cases nonempty : J.Nonempty
      · have sub : J ⊆ M := fun j hj => by
          by_contra no
          exact full ⟨j,hj,fun inP => plus ⟨j,hj,inP⟩,no⟩
        obtain ⟨j,hj⟩ := nonempty
        exact (card_le_card sub).trans (b.trans (card_le_card (neg j (sub hj) ▸ incl hj)))
      · simp [not_nonempty_iff_eq_empty.mp nonempty]

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.FixedSlot
