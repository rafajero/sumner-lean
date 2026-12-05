import Sumner_TwinSlots

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.OldSite
open Finset FixedSlot
set_option maxRecDepth 20000

noncomputable def plus (z : Fin 3) (W : Finset (Fin 32)) := W.filter (fun v => v.val≤25+z.val)
noncomputable def minus (z : Fin 3) (W : Finset (Fin 32)) := W.filter (fun v => 25+z.val<v.val)
def needsPlus (z : Fin 3) := if z.val<2 then 2 else 1
def needsMinus (z : Fin 3) := if z.val<2 then 0 else 1
private noncomputable def P (z : Fin 3) : Finset (Fin 5) :=
  univ.filter (fun j => j.val=0 ∨ j.val=1 ∧ z.val<2)
private noncomputable def M (z : Fin 3) : Finset (Fin 5) :=
  univ.filter (fun j => j.val=1 ∧ 2≤z.val)

private theorem partition (z : Fin 3) (W : Finset (Fin 32)) : plus z W ∪ minus z W = W := by
  ext v
  simp only [plus,minus,mem_union,mem_filter]
  constructor
  · rintro (h|h) <;> exact h.1
  · intro mem
    by_cases le : v.val≤25+z.val
    · exact Or.inl ⟨mem,le⟩
    · exact Or.inr ⟨mem,by omega⟩

/-- The three exact directional demands are (2,0), (2,0), (1,1).
They characterize all permitted W, not just one chosen witness. -/
theorem capacity_iff (z : Fin 3) (W : Finset (Fin 32)) (extW : W ⊆ E) :
    Repair z W ↔ needsPlus z ≤ (plus z W).card ∧ needsMinus z ≤ (minus z W).card ∧ 5 ≤ W.card := by
  rw [repair_iff_rows z W extW]
  have pos (j) (hj : j∈P z) : rows z W j = plus z W := by
    ext v
    simp only [rows,plus,mem_filter]
    exact and_congr_right (fun _ => (by decide : ∀ w i, i∈P w → ∀ v, accepts w i v ↔ v.val≤25+w.val) z j hj v)
  have neg (j) (hj : j∈M z) : rows z W j = minus z W := by
    ext v
    simp only [rows,minus,mem_filter]
    exact and_congr_right (fun _ => (by decide : ∀ w i, i∈M w → ∀ v, accepts w i v ↔ 25+w.val<v.val) z j hj v)
  have flex (j) (hp : j∉P z) (hm : j∉M z) : rows z W j=plus z W ∪ minus z W := by
    rw [partition]
    ext v
    simp only [rows,mem_filter]
    exact and_iff_left ((by decide : ∀ w i, i∉P w → i∉M w → ∀ v, accepts w i v) z j hp hm v)
  rw [flexible_iff (rows z W) (P z) (M z) (plus z W) (minus z W) pos neg flex,partition]
  rw [(by decide : ∀ w, (P w).card=needsPlus w) z,(by decide : ∀ w, (M w).card=needsMinus w) z]
  rfl

/-- A common five-site set supports all three destinations with the
prescribed leaf at 0, though the other leaves' assignment may vary. -/
theorem common_five (z : Fin 3) : Repair z {12,13,14,15,28} := by
  let W : Finset (Fin 32) := {12,13,14,15,28}
  apply (capacity_iff z W (by decide)).mpr
  exact (by decide : ∀ w, needsPlus w ≤ (plus w W).card ∧ needsMinus w ≤ (minus w W).card ∧ 5≤W.card) z

/-- Even a completely unrestricted copy of this 17-vertex tree needs
five external sites: there are only twelve host sites of index below 12. -/
theorem five_necessary (h : Fin 17 ↪ Fin 32) (W : Finset (Fin 32))
    (available : ∀ i, 12≤(h i).val → h i∈W) : 5 ≤ W.card := by
  let T := univ.filter (fun v : Fin 32 => v.val<12)
  have sub : univ.map h ⊆ T ∪ W := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    by_cases small : (h i).val<12
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,small⟩)
    · exact mem_union_right _ (available i (by omega))
  have n := (card_le_card sub).trans (card_union_le T W)
  rw [card_map,card_univ,Fintype.card_fin,show T.card=12 from by decide] at n
  omega

/-- Every choice of five surviving external sites works after choosing
between destinations 10 and 11. Four can never suffice. -/
theorem adaptive_iff (W : Finset (Fin 32)) (extW : W ⊆ E) :
    (Repair 1 W ∨ Repair 2 W) ↔ 5 ≤ W.card := by
  constructor
  · rintro (⟨h,_,_,_,ok⟩|⟨h,_,_,_,ok⟩) <;> exact five_necessary h W ok
  · intro five
    by_cases enough : 2 ≤ (plus 1 W).card
    · exact Or.inl ((capacity_iff 1 W extW).mpr ⟨enough,Nat.zero_le _,five⟩)
    apply Or.inr
    apply (capacity_iff 2 W extW).mpr
    have dis := card_union_le (plus 2 W) (minus 2 W)
    rw [partition] at dis
    have small : (minus 2 W).card ≤ 4 := by
      let tail := univ.filter (fun v : Fin 32 => 27<v.val)
      have sub : minus 2 W ⊆ tail := fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
      exact (card_le_card sub).trans_eq (by decide)
    have step : plus 2 W ⊆ insert 27 (plus 1 W) := by
      intro v hv
      obtain ⟨mem,cap⟩ := mem_filter.mp hv
      change v.val≤27 at cap
      by_cases c : v.val≤26
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem,c⟩)
      · exact mem_insert.mpr (Or.inl (Fin.ext (by change v.val=27; omega)))
    have bound := (card_le_card step).trans (card_insert_le 27 (plus 1 W))
    change 1 ≤ (plus 2 W).card ∧ 1 ≤ (minus 2 W).card ∧ _
    omega

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.OldSite
