import Sumner_DirectionBoards

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples
open Finset Forced17
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

/-- Rank, capacity of the other parents plus 3, outgoing score, incoming score. -/
def expected (m : Fin 4) (z : Fin 32) : ℕ × ℕ × ℕ × ℕ :=
  if m.val<2 then
    if z=9 then (6,8,6,25) else if z=10 then (7,8,24,7)
    else if z=15 then (8,8,23,11) else (7,8,7,25)
  else (7,8,7,25)

theorem exact_scores (m : Fin 4) (z : Fin 32) (h : legal m z) : score m z=expected m z := by
  obtain ⟨i,hi⟩ := (find_row m z).mp h
  have e := score_table i
  have result := (by decide : ∀ i : Fin 15,
    values i=expected (cases.get! i.val).1 (cases.get! i.val).2) i
  change score (cases.get! i.val).1 (cases.get! i.val).2 = _ at e
  rw [hi] at e result
  exact e.trans result

def mid (m : Fin 4) (v : Fin 32) := Q v ∧ R m 10 v ∧ R m v 9
instance (m v) : Decidable (mid m v) := by unfold mid; infer_instance

/-- The same opposite failures produce 22 geometric choices in each host. -/
theorem opposite_examples : ∀ m : Fin 4, m.val<2 →
    score m 9=(6,8,6,25) ∧ score m 10=(7,8,24,7) ∧
    (univ.filter (mid m)).card=22 := by
  intro m small
  have sites := (by decide : ∀ m : Fin 4, m.val<2 →
    legal m 9 ∧ legal m 10 ∧ (univ.filter (mid m)).card=22) m small
  rw [exact_scores m 9 sites.1,exact_scores m 10 sites.2.1]
  exact ⟨by simp [expected,small],by simp [expected,small],sites.2.2⟩

/-- Even the new legal intermediate 11 still misses a leaf in the first model. -/
theorem blocked_middle :
    (∀ v, mid 0 v ∧ legal 0 v ↔ v=0 ∨ v=11) ∧
    (∀ v, mid 0 v → legal 0 v → rank (rows 0 v 0)=7) := by
  have pos : ∀ v, mid 0 v ∧ legal 0 v ↔ v=0 ∨ v=11 := by decide
  refine ⟨pos,?_⟩
  intro v hm h
  change (score 0 v).1=7
  rw [exact_scores 0 v h]
  rcases (pos v).1 ⟨hm,h⟩ with rfl|rfl <;> decide

/-- Reversing the edge 1--15 makes a third intermediate legal and it embeds all leaves. -/
theorem open_middle :
    (∀ u v, (R 0 u v ↔ R 1 u v) ↔ ¬((u=1 ∧ v=15) ∨ (u=15 ∧ v=1))) ∧
    (∀ v, mid 1 v ∧ legal 1 v ↔ v=0 ∨ v=11 ∨ v=15) ∧
    rank (rows 1 15 0)=8 := by
  refine ⟨by decide,by decide,?_⟩
  exact congrArg Prod.fst (exact_scores 1 15 (by decide))

/-- In both same-sign models every legal relocation has a unique outgoing failure. -/
theorem all_outgoing (m : Fin 4) (hm : 2≤m.val) :
    (∀ z, legal m z ↔ z=0 ∨ z=9 ∨ z=10) ∧
    (∀ z, legal m z → score m z=(7,8,7,25)) := by
  refine ⟨(by decide : ∀ m : Fin 4, 2≤m.val → ∀ z, legal m z ↔ z=0 ∨ z=9 ∨ z=10) m hm,?_⟩
  intro z hz
  rw [exact_scores m z hz]
  simp [expected,show ¬ m.val<2 by omega]

def Deficient (m : Fin 4) (z : Fin 32) (J : Finset (Fin 8)) := (J.biUnion (rows m z 0)).card<J.card
noncomputable instance (m z J) : Decidable (Deficient m z J) := inferInstanceAs (Decidable (_<_))
private noncomputable def small : Finset (Fin 8) := {0,1,3,4}

/-- Failure of the same sign can require incompatible Hall witnesses at 9 and 10. -/
theorem no_common : ¬∃ J : Finset (Fin 8), ∀ z, legal 2 z → Deficient 2 z J := by
  rintro ⟨J,h⟩
  have nine := h 9 (by decide)
  have ten := h 10 (by decide)
  have wide : ∀ l, l∉small → 8≤(rows 2 9 0 l).card := by decide
  have sub : J⊆small := by
    intro l yes
    by_contra no
    have included : rows 2 9 0 l ⊆ J.biUnion (rows 2 9 0) := fun v hv => mem_biUnion.mpr ⟨l,yes,hv⟩
    have upper : J.card≤8 := (card_le_card (subset_univ J)).trans_eq (by decide)
    have width := wide l no
    have count := card_le_card included
    unfold Deficient at nine
    omega
  have check : ∀ K∈small.powerset, ¬(Deficient 2 9 K ∧ Deficient 2 10 K) := by decide
  exact check J (mem_powerset.mpr sub) ⟨nine,ten⟩

/-- The pair of outgoing leaves is deficient everywhere even in a robustly connected host. -/
theorem shared_pair : ∀ z, legal 3 z → Deficient 3 z {0,1} := by decide

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples
