import Sumner_WindowPrefix

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long

/-- The first and last indices replacing a slot when m new positions are inserted. -/
noncomputable def firstPos (m : ℕ) (h i : Fin 10) : Fin (m+10) :=
  ⟨if i.val ≤ h.val then i.val else i.val+m,by split <;> omega⟩
noncomputable def lastPos (m : ℕ) (h i : Fin 10) : Fin (m+10) :=
  ⟨if i.val < h.val then i.val else i.val+m,by split <;> omega⟩
noncomputable def shrink (m : ℕ) (h : Fin 10) (i : Fin (m+10)) : Fin 10 :=
  ⟨if i.val < h.val then i.val else if i.val ≤ h.val+m then h.val else i.val-m,by
    split <;> first | omega | split <;> omega⟩

private theorem covers (m : ℕ) (h : Fin 10) (i : Fin (m+10)) :
    (firstPos m h (shrink m h i)).val ≤ i.val ∧ i.val ≤ (lastPos m h (shrink m h i)).val := by
  unfold shrink firstPos lastPos; dsimp; split_ifs <;> omega

private theorem unique_slot {m : ℕ} (h a : Fin 10) (i : Fin (m+10))
    (lo : (firstPos m h a).val ≤ i.val) (hi : i.val ≤ (lastPos m h a).val) :
    shrink m h i = a := by
  apply Fin.ext; unfold firstPos at lo; unfold lastPos at hi; unfold shrink
  dsimp at *; split_ifs at * <;> omega

private theorem span (m : ℕ) (h i : Fin 10) :
    (lastPos m h i).val = (firstPos m h i).val + (if i = h then m else 0) := by
  by_cases eq : i=h
  · subst i; simp [lastPos,firstPos]
  · have diff : i.val ≠ h.val := fun h => eq (Fin.ext h)
    simp only [firstPos,lastPos,if_neg eq,Nat.add_zero]; split_ifs <;> omega

/-- Inflating corresponding slots on both sides lifts an injection of the ten roles. -/
noncomputable def stretch (m : ℕ) (c : Fin 10) (w : Fin 10 ↪ Fin 10) (hit : w c = 3) :
    Fin (m+10) ↪ Fin (m+10) := by
  let val (i : Fin (m+10)) := (firstPos m 3 (w (shrink m c i))).val +
    (i.val - (firstPos m c (shrink m c i)).val)
  have bounds (i : Fin (m+10)) : (firstPos m 3 (w (shrink m c i))).val ≤ val i ∧
      val i ≤ (lastPos m 3 (w (shrink m c i))).val := by
    obtain ⟨lo,hi⟩ := covers m c i
    rw [span] at hi ⊢
    have eq : w (shrink m c i) = 3 ↔ shrink m c i = c := hit ▸ w.injective.eq_iff
    rw [if_congr eq rfl rfl]; dsimp [val]; omega
  let f (i : Fin (m+10)) : Fin (m+10) := ⟨val i,(Nat.lt_of_le_of_lt (bounds i).2 (lastPos m 3 _).isLt)⟩
  refine ⟨f,?_⟩
  intro i j eq
  have si := unique_slot 3 (w (shrink m c i)) (f i) (bounds i).1 (bounds i).2
  have sj := unique_slot 3 (w (shrink m c j)) (f j) (bounds j).1 (bounds j).2
  rw [eq,sj] at si
  have same := (w.injective si).symm
  have hv := congrArg Fin.val eq
  change val i = val j at hv
  dsimp [val] at hv
  rw [same] at hv
  have h₁ := (covers m c i).1; rw [same] at h₁
  have h₂ := (covers m c j).1
  apply Fin.ext; omega

theorem stretch_first (m : ℕ) (c : Fin 10) (w : Fin 10 ↪ Fin 10) (hit : w c = 3) (i : Fin 10) :
    stretch m c w hit (firstPos m c i) = firstPos m 3 (w i) := by
  have bound : (firstPos m c i).val ≤ (lastPos m c i).val := by rw [span]; omega
  have eq := unique_slot c i (firstPos m c i) le_rfl bound
  apply Fin.ext; change _ + (_ - _) = _; rw [eq]; omega

theorem stretch_last (m : ℕ) (c : Fin 10) (w : Fin 10 ↪ Fin 10) (hit : w c = 3) (i : Fin 10) :
    stretch m c w hit (lastPos m c i) = lastPos m 3 (w i) := by
  have bound : (firstPos m c i).val ≤ (lastPos m c i).val := by rw [span]; omega
  have eq := unique_slot c i (lastPos m c i) bound le_rfl
  apply Fin.ext; change _ + (_ - _) = _; rw [eq,span,span]
  have iff_ : w i = 3 ↔ i = c := hit ▸ w.injective.eq_iff
  rw [if_congr iff_ rfl rfl]; omega

theorem stretch_inside (m : ℕ) (c : Fin 10) (w : Fin 10 ↪ Fin 10) (hit : w c = 3)
    (i : Fin (m+10)) (lo : c.val ≤ i.val) (hi : i.val ≤ c.val+m) :
    (stretch m c w hit i).val = 3+(i.val-c.val) := by
  have eq := unique_slot c c i (by simpa [firstPos] using lo) (by simpa [lastPos] using hi)
  change _ + (_ - _) = _; rw [eq,hit]; simp [firstPos]; rfl

/-- An expanded-spine step either lies inside the thick slot or joins two successive old slots. -/
theorem step_cases {m : ℕ} (c : Fin 10) (hc : 2 ≤ c.val ∧ c.val < 7)
    (j : ℕ) (lo : 2 ≤ j) (hi : j < m+8) :
    (c.val ≤ j ∧ j < c.val+m) ∨
      ∃ (a b : Fin 10), 2 ≤ a.val ∧ a.val < 8 ∧ b.val = a.val+1 ∧
        (lastPos m c a).val = j ∧ (firstPos m c b).val = j+1 := by
  by_cases left : j < c.val
  · right; refine ⟨⟨j,by omega⟩,⟨j+1,by omega⟩,lo,by change j<8; omega,rfl,?_,?_⟩ <;>
      simp [firstPos,lastPos,left,show j+1 ≤ c.val by omega]
  by_cases mid : j < c.val+m
  · exact Or.inl ⟨by omega,mid⟩
  · right; refine ⟨⟨j-m,by omega⟩,⟨j-m+1,by omega⟩,by change 2≤j-m; omega,by change j-m<8; omega,rfl,?_,?_⟩ <;>
      dsimp [firstPos,lastPos] <;> split_ifs <;> omega

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long
