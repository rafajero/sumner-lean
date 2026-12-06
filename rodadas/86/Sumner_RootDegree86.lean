import Sumner_ForcedCut85

namespace SumnerLocal.ThreeArmBounds.Pivot.Round86
open Finset MixedBrooms SinkExtension Attachment.Graft MixedBrooms.Attachment.Turn.Labels
open Round85.LastLeaf
open scoped Classical
variable {X V : Type} [Fintype X] [Fintype V]

/-- A correct unused site at the specified copy of the parent. -/
def Fits (R : V → V → Prop) (b : Bool) (p : X) (f : X ↪ V) : Prop :=
  ∃ x∈LeafHall.free f, orient R b (f p) x

/-- Keep every vertex of the pruned copy and put the new leaf at the specified site. -/
theorem extend_at {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    {v x : V} {f : X ↪ V} (h : Rooted D R p v f) (hx : x∈LeafHall.free f)
    (arc : orient R b (f p) x) :
    ∃ e : X ⊕ Fin 1 ↪ V, (∀ i, e (.inl i)=f i) ∧ e (.inr 0)=x ∧
      ∀ i j, LeafTransfer.Add D p b 1 i j → R (e i) (e j) := by
  let leaf : Fin 1 ↪ V := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩
  let e := combine f leaf (fun i _ => (LeafHall.mem_free f x).mp hx i)
  refine ⟨e,fun _ => rfl,rfl,?_⟩
  rintro (i|i) (j|j) a
  · exact h.2 i j a
  · obtain ⟨rfl,rfl⟩ := a; exact arc
  · obtain ⟨rfl,rfl⟩ := a; exact arc
  · exact a.elim

theorem extend_here {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    {v : V} {f : X ↪ V} (h : Rooted D R p v f) (can : Fits R b p f) :
    ∃ e : X ⊕ Fin 1 ↪ V, (∀ i, e (.inl i)=f i) ∧
      ∀ i j, LeafTransfer.Add D p b 1 i j → R (e i) (e j) := by
  obtain ⟨x,hx,arc⟩ := can
  obtain ⟨e,kept,_,ok⟩ := extend_at h hx arc
  exact ⟨e,kept,ok⟩

/-- Unused sites and the occupied images of oppositely incident neighbors of p. -/
noncomputable def marked (D : X → X → Prop) (p : X) (b : Bool) (f : X ↪ V) : Finset V :=
  LeafHall.free f ∪ (opposite D b p).map f

theorem marked_card (D : X → X → Prop) (p : X) (b : Bool) (f : X ↪ V) :
    (marked D p b f).card=Fintype.card V-Fintype.card X+(opposite D b p).card := by
  classical
  have dis : Disjoint (LeafHall.free f) ((opposite D b p).map f) := by
    apply disjoint_left.mpr
    intro x hx used
    obtain ⟨i,_,rfl⟩ := mem_map.mp used
    exact (LeafHall.mem_free f (f i)).mp hx i rfl
  unfold marked
  rw [card_union_of_disjoint dis]
  simp only [LeafHall.free,card_compl,card_map,card_univ]

/-- This is a fixed-copy equivalence. No assumption on other embeddings is needed. -/
theorem blocked_iff {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    {v : V} {f : X ↪ V} (tour : Tournament R) (h : Rooted D R p v f) :
    ¬ Fits R b p f ↔ marked D p b f ⊆ opposite R b v := by
  classical
  constructor
  · intro no x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp hx with free|known
    · have diff : x ≠ f p := fun e => (LeafHall.mem_free f x).mp free p e.symm
      rw [← h.1]
      apply ((orient_law tour b) x (f p)).mpr
      exact ⟨diff,fun e => no ⟨x,free,e⟩⟩
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp known
      have a := (mem_filter.mp hi).2
      rw [← h.1]
      cases b
      · exact h.2 _ _ a
      · exact h.2 _ _ a
  · rintro sub ⟨x,hx,arc⟩
    have opp := (mem_filter.mp (sub (mem_union_left _ hx))).2
    rw [← h.1] at opp
    exact (((orient_law tour b) _ _).mp arc).2 opp

theorem fits_of_degree {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    {v : V} {f : X ↪ V} (tour : Tournament R) (h : Rooted D R p v f)
    (deg : (opposite R b v).card < Fintype.card V-Fintype.card X+(opposite D b p).card) :
    Fits R b p f := by
  classical
  by_contra no
  have c := card_le_card ((blocked_iff tour h).mp no)
  rw [marked_card] at c
  omega

/-- At equality the set that must be changed includes the opposite tree neighbors. -/
theorem boundary_iff {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    {v : V} {f : X ↪ V} (tour : Tournament R) (h : Rooted D R p v f)
    (deg : (opposite R b v).card=Fintype.card V-Fintype.card X+(opposite D b p).card) :
    ¬ Fits R b p f ↔ marked D p b f=opposite R b v := by
  rw [blocked_iff tour h]
  constructor
  · intro sub; exact eq_of_subset_of_card_le sub (by rw [marked_card,deg])
  · intro eq; rw [eq]

theorem fits_of_two_marked {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    {v : V} {f g : X ↪ V} (tour : Tournament R) (hf : Rooted D R p v f) (hg : Rooted D R p v g)
    (deg : (opposite R b v).card≤Fintype.card V-Fintype.card X+(opposite D b p).card)
    (diff : marked D p b f≠marked D p b g) : Fits R b p f ∨ Fits R b p g := by
  classical
  by_cases less : (opposite R b v).card<Fintype.card V-Fintype.card X+(opposite D b p).card
  · exact Or.inl (fits_of_degree tour hf less)
  have eq := le_antisymm deg (le_of_not_gt less)
  by_cases fits : Fits R b p f
  · exact Or.inl fits
  · right; by_contra ng
    exact diff (((boundary_iff tour hf eq).mp fits).trans ((boundary_iff tour hg eq).mp ng).symm)

end SumnerLocal.ThreeArmBounds.Pivot.Round86
