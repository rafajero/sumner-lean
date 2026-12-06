import Sumner_RootDegree86

namespace SumnerLocal.ThreeArmBounds.Pivot.Round86
open Finset MixedBrooms SinkExtension Attachment.Graft
open Round85.LastLeaf
open scoped Classical
variable {X V : Type} [Fintype X] [Fintype V]

/-- The unique incident arc of l is the specified arc at q. True means q → l. -/
def Pendant (D : X → X → Prop) (q l : X) (s : Bool) : Prop :=
  q≠l ∧ (∀ i, D i l ↔ i=q ∧ s=true) ∧ (∀ j, D l j ↔ j=q ∧ s=false)

/-- Two oppositely oriented pendant vertices attached at a different parent. -/
structure Siblings (D : X → X → Prop) (p : X) where
  q : X
  plus : X
  minus : X
  other : q≠p
  plus_ne : plus≠p
  minus_ne : minus≠p
  outLeaf : Pendant D q plus true
  inLeaf : Pendant D q minus false

/-- Relocating a pendant vertex changes exactly its image and frees its old site. -/
theorem relocate_pendant {D : X → X → Prop} {R : V → V → Prop} {p q l : X} {s : Bool}
    {f : X ↪ V} {v x : V} (h : Rooted D R p v f) (leaf : Pendant D q l s) (lp : l≠p)
    (fresh : x∈LeafHall.free f) (arc : orient R s (f q) x) :
    ∃ g : X ↪ V, Rooted D R p v g ∧ g l=x ∧ (∀ i, i≠l → g i=f i) ∧ f l∈LeafHall.free g := by
  classical
  let g := f.trans (Equiv.swap (f l) x).toEmbedding
  have moved : g l=x := Equiv.swap_apply_left _ _
  have kept (i : X) (ne : i≠l) : g i=f i :=
    Equiv.swap_apply_of_ne_of_ne (fun eq => ne (f.injective eq)) ((LeafHall.mem_free f x).mp fresh i)
  refine ⟨g,⟨(kept p lp.symm).trans h.1,?_⟩,moved,kept,?_⟩
  · intro i j e
    by_cases il : i=l
    · subst i
      obtain ⟨rfl,rfl⟩ := (leaf.2.2 j).mp e
      rw [moved,kept _ leaf.1]; exact arc
    · by_cases jl : j=l
      · subst j
        obtain ⟨rfl,rfl⟩ := (leaf.2.1 i).mp e
        rw [kept _ leaf.1,moved]; exact arc
      · rw [kept i il,kept j jl]; exact h.2 i j e
  · apply (LeafHall.mem_free g _).mpr
    intro i eq
    by_cases e : i=l
    · subst i; exact (LeafHall.mem_free f x).mp fresh l (eq.symm.trans moved)
    · exact e (f.injective ((kept i e).symm.trans eq))

/-- A single relocatable leaf can release a suitable site at any parent degree. -/
theorem finish_by_relocation {D : X → X → Prop} {R : V → V → Prop} {p q l : X}
    {s b : Bool} {f : X ↪ V} {v x : V} (h : Rooted D R p v f) (leaf : Pendant D q l s)
    (lp : l≠p) (free : x∈LeafHall.free f) (move : orient R s (f q) x)
    (gain : orient R b (f p) (f l)) :
    ∃ e : X ⊕ Fin 1 ↪ V, (∀ i j, LeafTransfer.Add D p b 1 i j → R (e i) (e j)) ∧
      e (.inr 0)=f l ∧ e (.inl l)=x ∧ ∀ i, i≠l → e (.inl i)=f i := by
  obtain ⟨g,root,moved,kept,vacant⟩ := relocate_pendant h leaf lp free move
  obtain ⟨e,stays,last,ok⟩ := extend_at (b:=b) root vacant (by rw [kept p lp.symm]; exact gain)
  exact ⟨e,ok,last,(stays l).trans moved,fun i ne => (stays i).trans (kept i ne)⟩

private theorem outside_marked {D : X → X → Prop} {p q l : X} {s : Bool}
    (b : Bool) (f : X ↪ V) (leaf : Pendant D q l s) (other : q≠p) : f l∉marked D p b f := by
  classical
  intro h
  rcases mem_union.mp h with free|images
  · exact (LeafHall.mem_free f _).mp free l rfl
  · obtain ⟨i,hi,eq⟩ := mem_map.mp images
    have il := f.injective eq
    subst i
    have a := (mem_filter.mp hi).2
    cases b
    · exact other ((leaf.2.1 p).mp a).1.symm
    · exact other ((leaf.2.2 p).mp a).1.symm

/-- At any free x exactly one of the two required orientations is available. -/
theorem sibling_move {D : X → X → Prop} {R : V → V → Prop} {p : X} {v x : V}
    {f : X ↪ V} (tour : Tournament R) (h : Rooted D R p v f) (s : Siblings D p)
    (b : Bool) (fresh : x∈LeafHall.free f) :
    ∃ l, (l=s.plus ∨ l=s.minus) ∧ f l∉marked D p b f ∧
      ∃ g : X ↪ V, Rooted D R p v g ∧ g l=x ∧ (∀ i, i≠l → g i=f i) ∧ f l∈LeafHall.free g := by
  classical
  by_cases out : R (f s.q) x
  · exact ⟨s.plus,Or.inl rfl,outside_marked b f s.outLeaf s.other,
      relocate_pendant h s.outLeaf s.plus_ne fresh out⟩
  · have inc : R x (f s.q) := (tour _ _).mpr ⟨((LeafHall.mem_free f x).mp fresh s.q).symm,out⟩
    exact ⟨s.minus,Or.inr rfl,outside_marked b f s.inLeaf s.other,
      relocate_pendant h s.inLeaf s.minus_ne fresh inc⟩

/-- One legal leaf relocation or the initial placement finishes the tree, even
at the corrected boundary with arbitrarily many mandatory opposite neighbors. -/
theorem sibling_boundary {D : X → X → Prop} {R : V → V → Prop} {p : X} {v x : V}
    {f : X ↪ V} (tour : Tournament R) (h : Rooted D R p v f) (s : Siblings D p)
    (b : Bool) (fresh : x∈LeafHall.free f)
    (deg : (opposite R b v).card ≤ Fintype.card V-Fintype.card X+(opposite D b p).card) :
    ∃ e : X ⊕ Fin 1 ↪ V, (∀ i j, LeafTransfer.Add D p b 1 i j → R (e i) (e j)) ∧
      e (.inl p)=v ∧ ((∀ i, e (.inl i)=f i) ∨ ∃ l, (l=s.plus ∨ l=s.minus) ∧
        e (.inl l)=x ∧ ∀ i, i≠l → e (.inl i)=f i) := by
  classical
  obtain ⟨l,member,outside,g,root,moved,kept,vacant⟩ := sibling_move tour h s b fresh
  have diff : marked D p b f≠marked D p b g := by
    intro eq; apply outside; rw [eq]; exact mem_union_left _ vacant
  rcases fits_of_two_marked tour h root deg diff with before|after
  · obtain ⟨e,fixes,ok⟩ := extend_here h before
    exact ⟨e,ok,(fixes p).trans h.1,Or.inl fixes⟩
  · obtain ⟨e,fixes,ok⟩ := extend_here root after
    exact ⟨e,ok,(fixes p).trans root.1,Or.inr ⟨l,member,(fixes l).trans moved,
      fun i ne => (fixes i).trans (kept i ne)⟩⟩

/-- t disjoint opposite-leaf pairs give t distinct sites that can each be freed.
They may use the same spare vertex in different copies. -/
theorem siblings_degree {D : X → X → Prop} {R : V → V → Prop} {p : X} {v x : V}
    {f : X ↪ V} (tour : Tournament R) (h : Rooted D R p v f) (b : Bool)
    (fresh : x∈LeafHall.free f) (t : ℕ) (s : Fin t → Siblings D p)
    (apart : ∀ i j, i≠j → ∀ l, (l=(s i).plus ∨ l=(s i).minus) → ¬(l=(s j).plus ∨ l=(s j).minus))
    (no : ¬ Embeds (LeafTransfer.Add D p b 1) R) :
    Fintype.card V-Fintype.card X+(opposite D b p).card+t ≤ (opposite R b v).card := by
  classical
  have move (i : Fin t) := sibling_move tour h (s i) b fresh
  choose lbl member outsider g root _moved _kept vacant using move
  let positions : Fin t ↪ V := ⟨fun i => f (lbl i),by
    intro i j eq; by_contra ne
    exact apart i j ne (lbl i) (member i) ((f.injective eq).symm ▸ member j)⟩
  have block : ¬ Fits R b p f := by
    intro fits; obtain ⟨e,_,ok⟩ := extend_here h fits; exact no ⟨e,ok⟩
  have dis : Disjoint (univ.map positions) (marked D p b f) := by
    apply disjoint_left.mpr
    intro y hy; obtain ⟨i,_,rfl⟩ := mem_map.mp hy; exact outsider i
  have all : univ.map positions ∪ marked D p b f ⊆ opposite R b v := by
    apply union_subset
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_map.mp hy
      exact free_subset_opposite tour no (root i) (vacant i)
    · exact (blocked_iff tour h).mp block
  have c := card_le_card all
  rw [card_union_of_disjoint dis,marked_card] at c
  simp only [card_map,card_univ,Fintype.card_fin] at c
  omega

end SumnerLocal.ThreeArmBounds.Pivot.Round86
