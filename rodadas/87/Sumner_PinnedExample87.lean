import Sumner_PinnedLeaf87
import Sumner_SevenParents86

namespace SumnerLocal.ThreeArmBounds.Pivot.Round87.PinnedExample
open Finset MixedBrooms SinkExtension Attachment.Graft Round86 Round85.LastLeaf
open Round85.LastLeaf.Example Round86.SevenParents LeafHall.Exchange
set_option maxRecDepth 50000
set_option maxHeartbeats 25000000

private def goodRows : List (List (Fin 32)) := [
  [21, 8, 28, 0, 11, 27, 20, 31, 9, 10, 26, 6, 18, 3, 13, 25],
  [1, 2, 22, 23, 13, 17, 3, 6, 9, 11, 21, 31, 7, 25, 10, 30],
  [25, 20, 18, 30, 11, 29, 27, 5, 9, 13, 3, 7, 2, 8, 10, 26],
  [4, 31, 25, 3, 14, 19, 16, 23, 10, 11, 7, 27, 20, 29, 12, 30],
  [18, 4, 25, 2, 14, 31, 29, 6, 10, 12, 26, 5, 17, 20, 11, 28],
  [6, 25, 7, 22, 12, 19, 4, 18, 10, 14, 21, 31, 27, 24, 11, 16],
  [26, 16, 0, 5, 13, 3, 28, 1, 11, 12, 30, 24, 22, 20, 15, 4],
  [1, 31, 27, 28, 15, 25, 7, 22, 11, 13, 20, 4, 23, 30, 12, 24],
  [18, 16, 1, 6, 12, 19, 5, 7, 11, 15, 26, 4, 24, 27, 13, 20],
  [20, 19, 18, 24, 13, 28, 22, 0, 12, 9, 26, 5, 17, 3, 14, 7],
  [4, 29, 25, 0, 14, 7, 5, 17, 12, 13, 18, 23, 19, 28, 9, 1],
  [6, 1, 25, 0, 9, 20, 7, 23, 12, 14, 21, 2, 17, 28, 13, 30],
  [17, 0, 23, 25, 15, 1, 2, 3, 13, 10, 22, 6, 18, 29, 14, 30],
  [23, 21, 6, 8, 10, 18, 3, 19, 13, 14, 4, 17, 28, 25, 15, 5],
  [23, 21, 1, 8, 14, 6, 28, 5, 13, 15, 4, 17, 24, 26, 10, 25],
  [20, 7, 4, 6, 15, 19, 17, 25, 14, 9, 28, 16, 29, 5, 11, 18],
  [18, 3, 27, 4, 15, 20, 7, 23, 14, 11, 24, 16, 26, 5, 9, 0],
  [21, 19, 18, 25, 9, 23, 7, 8, 14, 15, 0, 16, 1, 3, 11, 17],
  [19, 7, 28, 0, 10, 24, 8, 20, 15, 9, 25, 16, 17, 6, 12, 3],
  [25, 23, 20, 27, 9, 7, 31, 5, 15, 10, 29, 16, 17, 26, 12, 18],
  [24, 6, 28, 3, 10, 2, 29, 1, 15, 12, 26, 16, 17, 27, 9, 21]]

private def goodAt (i : Fin 21) (j : Fin 16) : Fin 32 := (goodRows.get! i.val).get! j.val
private theorem goodInj : ∀ i, Function.Injective (goodAt i) := by decide
def goodCopy (i : Fin 21) : Fin 16 ↪ Fin 32 := ⟨goodAt i,goodInj i⟩
private def goodMasks : List ℕ := [1640747190, 1025364273, 2448150611, 359048039, 1240048523, 1955767087, 2863548356, 607078253, 4074915597, 3936456022, 3446771020, 2907540792, 2637765552, 3981515399, 3898415757, 3454022927, 4067046726, 4249891956, 3974391862, 1365797215, 3269224881]
private def goodVacant (i : Fin 21) (z : Fin 32) := (goodMasks.get! i.val).testBit z.val=true
private instance (i z) : Decidable (goodVacant i z) := inferInstanceAs (Decidable (_=true))
private theorem goodFree : ∀ i z, goodVacant i z ↔ ∀ j, goodAt i j≠z := by decide

theorem good_profile (i : Fin 21) :
    Rooted pruned R 8 (goodCopy i 8) (goodCopy i) ∧ high (goodCopy i 8) ∧ ¬Fits R true 8 (goodCopy i) ∧
    ∀ z, high z → R z (goodCopy i 8) → z∈LeafHall.free (goodCopy i) := by
  have legal : ∀ t j k, pruned j k → R (goodAt t j) (goodAt t k) := by decide
  have facts : ∀ t, high (goodAt t 8) ∧ (∀ z, goodVacant t z → ¬R (goodAt t 8) z) ∧
      ∀ z, high z → R z (goodAt t 8) → goodVacant t z := by decide
  refine ⟨⟨rfl,legal i⟩,(facts i).1,?_,?_⟩
  · rintro ⟨z,free,arc⟩
    exact (facts i).2.1 z ((goodFree i z).mpr ((LeafHall.mem_free (goodCopy i) z).mp free)) arc
  · intro z hz arc
    exact (LeafHall.mem_free (goodCopy i) z).mpr ((goodFree i z).mp ((facts i).2.2 z hz arc))

private def badRows : List (List (Fin 32)) := [
  [3, 2, 22, 13, 10, 21, 6, 18, 9, 5, 7, 24, 19, 28, 11, 29],
  [30, 21, 18, 12, 14, 1, 0, 8, 10, 2, 4, 25, 17, 23, 11, 28],
  [30, 20, 2, 13, 15, 31, 28, 4, 11, 5, 3, 23, 24, 27, 12, 16],
  [19, 8, 30, 9, 13, 1, 28, 3, 12, 23, 20, 18, 27, 21, 14, 24],
  [22, 8, 2, 14, 15, 1, 31, 6, 13, 25, 0, 7, 27, 24, 10, 26],
  [16, 31, 20, 9, 11, 30, 27, 7, 14, 25, 24, 29, 1, 17, 15, 8],
  [21, 16, 7, 9, 10, 22, 17, 19, 15, 23, 31, 1, 3, 0, 12, 28]]

private def badAt (i : Fin 7) (j : Fin 16) : Fin 32 := (badRows.get! i.val).get! j.val
private theorem badInj : ∀ i, Function.Injective (badAt i) := by decide
def badCopy (i : Fin 7) : Fin 16 ↪ Fin 32 := ⟨badAt i,badInj i⟩
private def badMasks : List ℕ := [3465793811, 2908332776, 644761539, 2789444853, 1891572280, 351024253, 1863608692]
private def badVacant (i : Fin 7) (z : Fin 32) := (badMasks.get! i.val).testBit z.val=true
private instance (i z) : Decidable (badVacant i z) := inferInstanceAs (Decidable (_=true))
private theorem badFree : ∀ i z, badVacant i z ↔ ∀ j, badAt i j≠z := by decide

theorem bad_profile (i : Fin 7) :
    Rooted pruned R 8 (badCopy i 8) (badCopy i) ∧ high (badCopy i 8) ∧ ¬Fits R true 8 (badCopy i) ∧
    ∀ z, high z → R z (badCopy i 8) → z∈LeafHall.free (badCopy i) := by
  have legal : ∀ t j k, pruned j k → R (badAt t j) (badAt t k) := by decide
  have facts : ∀ t, high (badAt t 8) ∧ (∀ z, badVacant t z → ¬R (badAt t 8) z) ∧
      ∀ z, high z → R z (badAt t 8) → badVacant t z := by decide
  refine ⟨⟨rfl,legal i⟩,(facts i).1,?_,?_⟩
  · rintro ⟨z,free,arc⟩
    exact (facts i).2.1 z ((badFree i z).mpr ((LeafHall.mem_free (badCopy i) z).mp free)) arc
  · intro z hz arc
    exact (LeafHall.mem_free (badCopy i) z).mpr ((badFree i z).mp ((facts i).2.2 z hz arc))

private def spareSite (i : Fin 21) : Fin 32 := ([4, 5, 0, 1, 19, 5, 2, 3, 21, 21, 2, 5, 19, 0, 0, 0, 19, 4, 21, 0, 0] : List (Fin 32)).get i

/-- Every prescribed high parent and internal successor admits a blocked copy
in which moving leaf 9 frees that successor and preserves every high predecessor. -/
theorem every_slot (v c : Fin 32) (hv : high v) (hc : high c) (vc : R v c) :
    ∃ (f : Fin 16 ↪ Fin 32) (x : Fin 32) (e : Fin 16 ⊕ Fin 1 ↪ Fin 32),
      Rooted pruned R 8 v f ∧ f 9=c ∧ ¬Fits R true 8 f ∧ x∈LeafHall.free f ∧
      (∀ z, high z → R z v → z∈LeafHall.free f) ∧
      (∀ j k, LeafTransfer.Add pruned 8 true 1 j k → R (e j) (e k)) ∧
      e (.inr 0)=c ∧ e (.inl 9)=x ∧ (∀ j, j≠9 → e (.inl j)=f j) ∧
      ∀ z, high z → R z v → ∀ j, e j≠z := by
  have allSlots : ∀ w y, high w → high y → R w y → ∃ i, goodAt i 8=w ∧ goodAt i 9=y := by decide
  obtain ⟨i,rfl,rfl⟩ := allSlots v c hv hc vc
  have spares : ∀ t, goodVacant t (spareSite t) ∧ R (goodAt t 0) (spareSite t) ∧ ¬high (spareSite t) := by decide
  let f := goodCopy i
  have fresh : spareSite i∈LeafHall.free f :=
    (LeafHall.mem_free f _).mpr ((goodFree i _).mp (spares i).1)
  have pendant : Pendant pruned 0 9 true := by unfold Pendant; decide
  obtain ⟨e,ok,last,moved,kept⟩ := finish_by_relocation (b:=true) (good_profile i).1 pendant
    (by decide : (9 : Fin 16)≠8) fresh (spares i).2.1 vc
  refine ⟨f,spareSite i,e,(good_profile i).1,rfl,(good_profile i).2.2.1,fresh,
    (good_profile i).2.2.2,ok,last,moved,kept,?_⟩
  intro z hz zv j
  have h := (LeafHall.mem_free f z).mp ((good_profile i).2.2.2 z hz zv)
  cases j with
  | inl k =>
    by_cases eq : k=9
    · rw [eq,moved]; exact fun e => (spares i).2.2 (e.symm ▸ hz)
    · rw [kept k eq]; exact h k
  | inr k =>
    rw [show k=0 from Subsingleton.elim _ _,last]; exact h _

def core (k : Fin 9) : Fin 16 := ⟨k.val,by omega⟩

/-- A different copy at the same parent can make completion impossible even
if all pendant leaves may be reassigned. Vertices 0 through 8 stay fixed. -/
theorem adverse_core (v : Fin 32) (hv : high v) :
    ∃ f : Fin 16 ↪ Fin 32, Rooted pruned R 8 v f ∧ ¬Fits R true 8 f ∧
      (∀ z, high z → R z v → z∈LeafHall.free f) ∧
      ¬∃ e : Fin 16 ⊕ Fin 1 ↪ Fin 32, (∀ j k, LeafTransfer.Add pruned 8 true 1 j k → R (e j) (e k)) ∧
        ∀ k : Fin 9, e (.inl (core k))=f (core k) := by
  have represented : ∀ w, high w → ∃ i, badAt i 8=w := by decide
  obtain ⟨i,rfl⟩ := represented v hv
  have scarce : ∀ t x, R (badAt t 8) x → x=badAt t 14 ∨ ∃ k, badAt t (core k)=x := by decide
  refine ⟨badCopy i,(bad_profile i).1,(bad_profile i).2.2.1,(bad_profile i).2.2.2,?_⟩
  rintro ⟨e,ok,keep⟩
  have root : e (.inl 8)=badAt i 8 := keep 8
  have force (j : Fin 16 ⊕ Fin 1) (ar : LeafTransfer.Add pruned 8 true 1 (.inl 8) j)
      (outside : ∀ k : Fin 9, Sum.inl (core k)≠j) : e j=badAt i 14 := by
    have hit := ok _ _ ar
    rw [root] at hit
    rcases scarce i (e j) hit with eq|⟨k,eq⟩
    · exact eq
    · exact False.elim (outside k (e.injective ((keep k).trans eq)))
  have left : e (.inl 14)=badAt i 14 := by
    apply force _ (by change pruned 8 14; decide)
    intro k eq
    have h := congrArg Fin.val (Sum.inl.inj eq)
    change k.val=14 at h
    omega
  have right : e (.inr 0)=badAt i 14 := force _ (by exact ⟨rfl,rfl⟩) (by simp)
  exact Sum.noConfusion (e.injective (left.trans right.symm))

/-- The certified order-26 bound for the pruning leaves six arbitrary sites free here. -/
theorem calibration (A : Finset (Fin 32)) (size : A.card≤6) : Avoids pruned R 8 A := by
  apply avoid_set_of_bound host_profile.1 _ _ (by exact @PairExample.pruned26)
  rw [Fintype.card_fin]; omega

end SumnerLocal.ThreeArmBounds.Pivot.Round87.PinnedExample

namespace SumnerLocal.ThreeArmBounds.Pivot.Round87
open Finset MixedBrooms SinkExtension Attachment.Graft Round86 Round85.LastLeaf

/-- Combine the induction hypothesis and the pinning lemma. This quantifies over
the same pruning that avoids the two prescribed predecessors. -/
theorem pinned_pruning {X V : Type} [Fintype X] [Fintype V] {D : X → X → Prop} {R : V → V → Prop}
    {p : X} {b : Bool} (tour : Tournament R) (pairs : AvoidsPairs D R p)
    (no : ¬Embeds (LeafTransfer.Add D p b 1) R) (P : Finset V)
    (defP : P=eligible D R p b (Fintype.card V-Fintype.card X+(opposite D b p).card))
    (seven : P.card=7) {a c v : V} (hv : v∈P) (ha : a∈predecessors (orient R b) P v)
    (hc : c∈predecessors (orient R b) P v) (ne : a≠c) :
    ∃ f : X ↪ V, Rooted D R p v f ∧ a∈LeafHall.free f ∧ c∈LeafHall.free f := by
  subst P
  obtain ⟨f,root,fa,fc⟩ := pairs a c ne
  have eq := pin_parent tour seven (pair_coverage tour pairs no) no
    (fun _ h => root_in_eligible tour no h) hv ha hc ne root fa fc
  exact ⟨f,⟨eq,root.2⟩,fa,fc⟩

end SumnerLocal.ThreeArmBounds.Pivot.Round87
