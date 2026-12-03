import Sumner_RunBound

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Run
open Graft

/-- The orientation choices at the hub, outer run, and connector are
independent. The inner run and its two predecessors point towards the bend. -/
theorem family_bound {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (s outer c : Bool) (a b l r : ℕ) (space : a+b+l+3*r+14 ≤ Fintype.card V)
    (degree : (2*a-1)+(2*(b+budget l 2)-1) < Fintype.card V) :
    HubCopy R s (Interior l r outer c false false) a b := by
  have bend := labelled_reset (upper r) c
  apply hub R ht s (rooted_stem bend (by decide) outer l) a b degree
  omega

theorem sumner {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (s outer c : Bool) (a b l r : ℕ) (balance : r ≤ a+b+l+4)
    (space : 2*(a+b+l+r+10)-2 ≤ Fintype.card V) :
    HubCopy R s (Interior l r outer c false false) a b := by
  apply family_bound R ht
  · omega
  · unfold budget; split <;> omega

theorem sixteen_in_twentyfour {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (space : 24 ≤ Fintype.card V) : HubCopy R true (Interior 0 2 true true false false) 4 0 := by
  apply family_bound R ht
  · simpa using space
  · simp [budget]; omega

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Run
