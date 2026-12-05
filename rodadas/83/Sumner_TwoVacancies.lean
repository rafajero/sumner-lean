import Sumner_OneParentChain

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TwoVacancies
open Finset MixedBrooms.Attachment.Graft
open scoped Classical
variable {H L V : Type} [Fintype H] [Fintype L] [Fintype V]

/-- Released positions and newly occupied positions are actual image differences.
This permits two chains with extra cycles, without assumptions on intermediate cores. -/
noncomputable def lost (f g : H ↪ V) : Finset V := (univ.map f) \ (univ.map g)
noncomputable def room (f : H ↪ V) (S Z : Finset V) := (free f ∪ S) \ Z

theorem free_after (f g : H ↪ V) : free g=room f (lost f g) (lost g f) := by
  classical
  ext v
  simp only [room,lost,free,mem_sdiff,mem_union,mem_compl]
  tauto

noncomputable def others (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (f : H ↪ V) (S Z : Finset V) (a l : L) : Finset V :=
  if l=a then ∅ else candidates R (room f S Z) (s l) (f (p l))

/-- Exact even when the displacement contains cycles. Only the distinguished
leaf may have a new parent image. Taking k=rank(old board)+1 tests strict gain. -/
theorem gain_iff (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (f g : H ↪ V) (S Z : Finset V) (a : L) (k : ℕ)
    (released : lost f g=S) (occupied : lost g f=Z)
    (stationary : ∀ l, l≠a → g (p l)=f (p l)) :
    let O := others R p s f S Z a
    let A := candidates R (room f S Z) (s a) (g (p a))
    (TerminalPair.Legal D R g ∧ ∃ idx : Fin k ↪ L, Extends D R (p ∘ idx) (s ∘ idx) g) ↔
      (∀ i j, D i j → R (g i) (g j)) ∧
      (k≤rank O ∨ (k=rank O+1 ∧ ∃ y∈A, y∉CriticalColumns.forced O)) := by
  classical
  dsimp only
  let O := others R p s f S Z a
  let A := candidates R (room f S Z) (s a) (g (p a))
  have slots := free_after f g
  rw [released,occupied] at slots
  have blank : O a=∅ := by simp [O,others]
  have rows : board R p s g=SingleRow.write O a A := by
    funext l
    by_cases eq : l=a
    · subst l; simp [board,slots,SingleRow.write,A]
    · simp [board,slots,SingleRow.write,O,others,eq,stationary l eq]
  constructor
  · rintro ⟨legal,ext⟩
    have attained := (partial_iff D R p s g legal k).mpr ext
    rw [rows] at attained
    exact ⟨legal,(SingleRow.threshold blank A k).mp attained⟩
  · rintro ⟨legal,test⟩
    refine ⟨legal,(partial_iff D R p s g legal k).mp ?_⟩
    rw [rows]
    exact (SingleRow.threshold blank A k).mpr test

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TwoVacancies
