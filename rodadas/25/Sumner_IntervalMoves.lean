import Sumner_MedianWindow

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior
open Median

/-- Neither move of one endpoint across its interval decreases the number
of backward edges in the displayed order. -/
def Stable {V : Type} (R : V → V → Prop) (K : List V) : Prop :=
  ∀ (A B C : List V) (x : V),
    (K = A ++ (x :: (B ++ C)) → cost R K ≤ cost R (A ++ (B ++ (x :: C)))) ∧
    (K = A ++ (B ++ (x :: C)) → cost R K ≤ cost R (A ++ (x :: (B ++ C))))

theorem stable_of_best {V : Type} {R : V → V → Prop} {K : List V} (best : Best R K) :
    Stable R K := by
  intro A B C x
  have h : (B ++ x :: C).Perm (x :: (B ++ C)) := List.perm_middle
  exact ⟨fun eq => best _ (eq ▸ h.append_left A),fun eq => best _ (eq ▸ h.symm.append_left A)⟩

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior
