import Sumner_LeafSlots

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.LeafSlots
open Graft

/-- One vertex on the distal directed run, with an arbitrary outer run,
hub leaves on either side, and all edge directions allowed. -/
theorem family_bound {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (s outer c e d : Bool) (a b l : ℕ)
    (space : a+b+l+17 ≤ Fintype.card V)
    (degree : (2*a-1)+(2*(b+budget l 2)-1) < Fintype.card V) :
    HubCopy R s (Interior l 1 outer c e d) a b := by
  have bend := labelled_reset (upper e d) c
  apply hub R ht s (rooted_stem bend (by decide) outer l) a b degree
  cases e <;> cases d <;> simp [needed] <;> omega

/-- For this subfamily even 2n−5 vertices suffice, where n=a+b+l+11. -/
theorem family_two_n_minus_five {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (s outer c e d : Bool) (a b l : ℕ) (space : 2*(a+b+l+11)-5 ≤ Fintype.card V) :
    HubCopy R s (Interior l 1 outer c e d) a b := by
  apply family_bound R ht
  · omega
  · unfold budget; split <;> omega

/-- Four incoming hub leaves, h→w→v←u←g and y→g in the fork. -/
theorem fifteen_in_twentyone {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (space : 21 ≤ Fintype.card V) : HubCopy R true (Interior 0 1 true true false false) 4 0 := by
  apply family_bound R ht
  · simpa using space
  · simp [budget]; omega

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.LeafSlots
