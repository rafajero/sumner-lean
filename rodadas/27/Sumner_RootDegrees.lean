import Sumner_MixedScore

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.RootDegrees
open Finset

theorem degree_total {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (x : V) :
    (nb R x).card + (nb (rev R) x).card + 1 = Fintype.card V := by
  classical
  have part : (nb R x)ᶜ = insert x (nb (rev R) x) := by
    ext v; simp only [mem_compl,mem_insert,mem_nb]
    by_cases eq : v=x
    · subst v; simp [show ¬ R x x from fun h => ((ht _ _).mp h).1 rfl]
    · simp [eq,rev,ht v x]
  have no : x ∉ nb (rev R) x := fun h => ((ht _ _).mp ((mem_nb (rev R) _ _).mp h)).1 rfl
  have hc := congrArg Finset.card part
  rw [card_compl,card_insert_of_not_mem no] at hc
  have := (nb R x).card_le_univ; omega

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.RootDegrees
