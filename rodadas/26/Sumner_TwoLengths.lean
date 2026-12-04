import Sumner_AllLengths
import Sumner_LongHigh

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long
open Graft Tail

/-- Subdivide independently before the interior leaf and after its junction. -/
noncomputable abbrev arm (s r : ℕ) := grow (branch (family (s+1))) r
noncomputable abbrev twoLengthTree (s r t u : ℕ) := tree (family (s+1)) r t u

/-- A spanning copy of the skeleton alone in a tournament of exactly its own order. -/
theorem spanning_skeleton {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (s : ℕ) (size : Fintype.card V = s+7) :
    ∃ f : Fin (s+7) ≃ V, Walk (s+1) R f ∧ R (f 1) (f 0) := by
  classical
  obtain ⟨e,_,fits,yp,_,_,_,_,_⟩ := extend_prefix (family (s+1)) (anchor s)
    V R ht Finset.univ 0 (by simp [size])
  have onto := (Fintype.bijective_iff_injective_and_card e).mpr
    ⟨e.injective,by simp [size]⟩
  exact ⟨Equiv.ofBijective e onto,fits_iff.mp fits,yp⟩

/-- The marked set is chosen by the adversary, before the copy is selected. -/
theorem marked_arm (s r : ℕ) : Guaranteed (Copy (arm s r)) (s+r+7) (2*s+2*r+16) := by
  intro V _ R ht M hm hn
  exact Interior.upper (family (s+1)) (extend_prefix _ (anchor s)) (high (s+1)) r
    V R ht M (by omega) (by omega)

/-- Increasing the host cutoff cannot compensate for fewer marks. -/
theorem necessary_marks (s r m N : ℕ) (h : Guaranteed (Copy (arm s r)) m N) :
    s+r+7 ≤ m := by
  have bound := Interior.lower (family (s+1)) (upstream (s+1)) r h
  omega

theorem exact_candidates (s r m N : ℕ) (room : 2*s+2*r+16 ≤ N) :
    Guaranteed (Copy (arm s r)) m N ↔ s+r+7 ≤ m := by
  refine ⟨necessary_marks s r m N,?_⟩
  intro count V _ R ht M hm hn
  exact marked_arm s r V R ht M (count.trans hm) (room.trans hn)

theorem tree_order (s r t u : ℕ) :
    Fintype.card (HubNodes (twoLengthTree s r t u) 4 0) = s+r+t+u+18 := by
  unfold twoLengthTree
  rw [Interior.order]
  omega

theorem mixed_sizes {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (s r t u : ℕ) (room : 2*s+2*r+2*t+26+(2*u-1) ≤ Fintype.card V) :
    HubCopy R true (twoLengthTree s r t u) 4 0 := by
  apply bend_first (marked_arm s r) R ht <;> omega

theorem whole_tree {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (s r : ℕ) (room : 2*(20+s+r)-15 ≤ Fintype.card V) :
    HubCopy R true (twoLengthTree s r 1 1) 4 0 :=
  one_out (family (s+1)) (extend_prefix _ (anchor s)) (high (s+1)) (by omega) R ht r 1
    (by omega) (by omega)

/-- First distance not covered by the preceding round: 23 tree vertices in 31 host vertices. -/
theorem twentythree_in_thirtyone {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (room : 31 ≤ Fintype.card V) : HubCopy R true (twoLengthTree 3 0 1 1) 4 0 :=
  whole_tree R ht 3 0 room

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long
