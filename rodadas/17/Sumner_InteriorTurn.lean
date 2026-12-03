import Sumner_TurnFamily

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels
open Graft

/-- An outer directed block, a bend, and an inner directed block ending at g.
Taking the outer direction equal to c and the inner direction opposite to c
gives one change of direction between the two blocks. -/
noncomputable abbrev Interior (l r : ℕ) (outer c inner d : Bool) :=
  stem (extend c (stem (forkShape d) inner r)) outer l

theorem interior_count (l r a b : ℕ) (outer c inner d : Bool) :
    Fintype.card (HubNodes (Interior l r outer c inner d) a b) = a+b+l+r+10 := by
  simp only [HubNodes,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,Interior,stem_count]
  change a+b+(1+(l+Fintype.card (Bool ⊕ (stem (forkShape d) inner r).Nodes))) = _
  rw [Fintype.card_sum,Fintype.card_bool,stem_count]
  change a+b+(1+(l+(2+(r+Fintype.card (Fin 7))))) = _
  rw [Fintype.card_fin]; omega

theorem interior_bound {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (s outer c inner d : Bool) (a b l r : ℕ)
    (localRoom : a+b+1+l+max ((if d then 9 else 8)+r+2)
        (3*budget r (if d then 3 else 4)+1) ≤ Fintype.card V)
    (degree : (2*a-1)+(2*(b+budget l 2)-1) < Fintype.card V) :
    HubCopy R s (Interior l r outer c inner d) a b := by
  have first := rooted_stem (labelled_fork d) (by cases d <;> decide) inner r
  have bend := labelled_reset first c
  apply hub R ht s (rooted_stem bend (by decide) outer l) a b degree
  omega

/-- Uniform sufficient condition for a distal run of arbitrary length.
For the outgoing leaf, r can be one larger than a+b+l. For the incoming
leaf, the simple bound needs five more vertices on the hub side. -/
theorem interior_sumner {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (s outer c inner d : Bool) (a b l r : ℕ)
    (balance : r = 0 ∨ (if d then r ≤ a+b+l+1 else r+5 ≤ a+b+l))
    (room : 2*(a+b+l+r+10)-2 ≤ Fintype.card V) :
    HubCopy R s (Interior l r outer c inner d) a b := by
  apply interior_bound R ht
  · cases r <;> cases d <;> simp [budget] at * <;> omega
  · unfold budget; split <;> omega

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels
