import Sumner_MedianWindow

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior
open Finset

/-- A directed triangle points to an entire transitive tournament. -/
def triangleTail (s : ℕ) : (Fin 3 ⊕ Fin s) → (Fin 3 ⊕ Fin s) → Prop :=
  Sum.elim (fun a => Sum.elim (fun b => b.val = (a.val+1)%3) (fun _ => True))
    (fun a => Sum.elim (fun _ => False) (fun b => a.val < b.val))

theorem triangleTail_law (s : ℕ) : Tournament (triangleTail s) := by
  rintro (a|a) (b|b)
  · have h : ∀ i j : Fin 3, (j.val = (i.val+1)%3 ↔ i ≠ j ∧ i.val ≠ (j.val+1)%3) := by decide
    simpa [triangleTail] using h a b
  · simp [triangleTail]
  · simp [triangleTail]
  · simp [triangleTail,← Fin.val_ne_iff]; omega

/-- Even an unanchored window containing just p→g←y followed by one
directed path can fail to span at every order s+3. -/
theorem no_spanning_fork (s : ℕ) (p y : Fin 3 ⊕ Fin s) (distinct : p ≠ y)
    (l : Fin (s+1) ↪ (Fin 3 ⊕ Fin s))
    (pg : triangleTail s p (l 0)) (yg : triangleTail s y (l 0))
    (path : ∀ i : Fin s, triangleTail s (l i.castSucc) (l i.succ)) : False := by
  have onRight : ∀ i, ∃ j : Fin s, l i = .inr j := by
    intro i; induction i using Fin.induction with
    | zero =>
      cases eq : l 0 with
      | inr j => exact ⟨j,rfl⟩
      | inl a =>
        rw [eq] at pg yg
        have unique : ∀ a i j : Fin 3, a.val = (i.val+1)%3 → a.val = (j.val+1)%3 → i=j := by decide
        cases p with
        | inr j => exact False.elim pg
        | inl i =>
          cases y with
          | inr j => exact False.elim yg
          | inl j => exact False.elim (distinct (congrArg Sum.inl (unique a i j pg yg)))
    | succ i ih =>
      obtain ⟨j,eq⟩ := ih
      have h := path i; rw [eq] at h
      cases next : l i.succ with
      | inr k => exact ⟨k,rfl⟩
      | inl a => rw [next] at h; exact False.elim h
  classical
  let emb : Fin (s+1) ↪ Fin s := ⟨fun i => Classical.choose (onRight i),by
    intro i j h
    apply l.injective
    exact (Classical.choose_spec (onRight i)).trans ((congrArg Sum.inr h).trans (Classical.choose_spec (onRight j)).symm)⟩
  have bound := Fintype.card_le_of_injective _ emb.injective
  simp at bound

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior
