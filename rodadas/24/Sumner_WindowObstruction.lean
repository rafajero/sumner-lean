import Sumner_AnchoredSeven

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Median

/-- Only consecutive edges follow the displayed seven-vertex order. -/
def backwardChords (a b : Fin 7) : Prop := b.val = a.val+1 ∨ b.val+1 < a.val

theorem backward_law : Tournament backwardChords := by
  intro i j; unfold backwardChords; rw [← Fin.val_ne_iff]; omega

theorem backward_chain (i : Fin 6) : backwardChords i.castSucc i.succ := Or.inl rfl

/-- A Hamilton path order alone cannot force the prescribed last position. -/
theorem no_last_copy : ¬ ∃ f : Fin 7 ↪ Fin 7, f 5 = 6 ∧ Skeleton backwardChords f := by
  rintro ⟨f,last,_,_,_,ub,bt,xb⟩
  have pred6 (a : Fin 7) (h : backwardChords a 6) : a.val = 5 := by
    change 6 = a.val+1 ∨ 7 < a.val at h; omega
  rw [last] at bt
  have b := pred6 _ bt
  have pred5 (a : Fin 7) (h : backwardChords a (f 4)) : a.val = 4 := by
    unfold backwardChords at h; omega
  exact (by decide : (3 : Fin 7) ≠ 6) (f.injective (Fin.ext ((pred5 _ ub).trans (pred5 _ xb).symm)))

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Median
