import Sumner_Flatten

namespace SumnerLocal.ThreeArmBounds.SignedTree
open Finset MixedBrooms
open scoped Classical

def Supports (T : SignedTree) (p : T.X) := ∃ y, y≠T.root ∧ T.par y=p ∧ T.up y=true
noncomputable def supports (T : SignedTree) : Finset T.X := univ.filter T.Supports

private theorem is_up_head (T : SignedTree) (s : T.Source) (h : T.Heads) (nr : h.val≠T.root) :
    T.up h.val=true := by
  cases hu : T.up h.val
  · have eq := (T.head_back nr hu).symm.trans h.property
    have le := (T.head_info s (T.par h.val)).2.1
    rw [eq] at le; exact False.elim ((Nat.not_lt_of_ge le) (T.tree.prior _ nr))
  · rfl

theorem support_exists (T : SignedTree) (s : T.Source) (size : 2 ≤ Fintype.card T.X) :
    1 ≤ T.supports.card := by
  have ex : ∃ x : T.X, x≠T.root := by
    by_contra! no
    have h := (Fintype.card_le_one_iff.mpr (fun x y => (no x).trans (no y).symm))
    omega
  obtain ⟨x,nr⟩ := ex
  let h := T.block s x
  have nh : h.val≠T.root := fun eq => nr ((T.head_info s x).2.2.mp eq)
  apply card_pos.mpr
  exact ⟨T.par h.val,mem_filter.mpr ⟨mem_univ _,h.val,nh,rfl,T.is_up_head s h nh⟩⟩

namespace Padding
variable {T : SignedTree}

/-- The internal vertices of the flattened tree are exactly the old vertices
with at least one forward child. Every dummy is terminal. -/
theorem internal (P : T.Padding) (s : T.Source) (z : P.Y) :
    z ∉ (P.flat s).tips ↔ ∃ x, z=Sum.inl x ∧ T.Supports x := by
  classical
  let A := P.flat s
  have charac : z∉A.tips ↔ ∃ y, Greedy.Child A.parent A.root z y := by
    change (¬ z∈A.tips) ↔ _
    rw [A.mem_tips z]
    constructor
    · intro ne; obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ ne
      exact ⟨y,(A.mem _ _).mp hy⟩
    · rintro ⟨y,hy⟩ nil; have m := (A.mem _ _).mpr hy; simp [nil] at m
  rw [charac]
  constructor
  · rintro ⟨y,ny,eq⟩
    let h := P.tag s y
    have nh : h.val≠T.root := fun a => ny ((P.root_tag s y).mp a)
    exact ⟨T.par h.val,eq.symm,h.val,nh,rfl,T.is_up_head s h nh⟩
  · rintro ⟨x,rfl,y,ny,py,uy⟩
    exact ⟨.inl y,fun e => ny (Sum.inl.inj e),
      congrArg Sum.inl ((congrArg T.par (T.head_up uy)).trans py)⟩

theorem tip_count (P : T.Padding) (s : T.Source) :
    (P.flat s).tips.card+T.supports.card = Fintype.card T.X+Fintype.card P.Extra := by
  classical
  let f := Function.Embedding.inl (α:=T.X) (β:=P.Extra)
  have eq : (univ \ (P.flat s).tips) = T.supports.map f := by
    ext z
    rw [mem_sdiff,mem_map]
    change (_ ∧ ¬ z∈(P.flat s).tips) ↔ _
    rw [P.internal s z]
    simp only [mem_univ,true_and,supports,mem_filter]
    constructor
    · rintro ⟨x,rfl,hx⟩; exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩; exact ⟨x,rfl,hx⟩
  have c := card_sdiff_add_card_eq_card (subset_univ (P.flat s).tips)
  rw [eq,card_map,card_univ] at c
  change T.supports.card+(P.flat s).tips.card=Fintype.card (T.X ⊕ P.Extra) at c
  rw [Fintype.card_sum] at c; omega

/-- Exact comparison of this construction's budget with the Sumner cutoff. -/
theorem fits_sumner_iff (P : T.Padding) (s : T.Source) (n2 : 2≤Fintype.card T.X) :
    (Fintype.card (P.flat s).Node+(P.flat s).tips.card ≤ 2*Fintype.card T.X-2+1)
      ↔ 2*Fintype.card P.Extra+1 ≤ T.supports.card := by
  have eq := P.tip_count s
  change Fintype.card (T.X ⊕ P.Extra)+_ ≤ _ ↔ _
  rw [Fintype.card_sum]; omega

theorem at_sumner (P : T.Padding) (s : T.Source) (cap : P.Capacity s)
    (n2 : 2≤Fintype.card T.X) (budget : 2*Fintype.card P.Extra+1≤T.supports.card)
    {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (room : 2*Fintype.card T.X-2 ≤ Fintype.card V) :
    ∃ f : T.X ↪ V, ∀ u v, T.Arc u v → R (f u) (f v) := by
  apply P.embed_original s cap R ht
  exact ((P.fits_sumner_iff s n2).mpr budget).trans (Nat.add_le_add_right room 1)

end Padding

noncomputable def noExtra (T : SignedTree) : T.Padding := ⟨Empty,inferInstance,Empty.elim,fun e => e.elim⟩

/-- With no added slots the original and auxiliary vertex sets are in bijection. -/
noncomputable def sameVertices (T : SignedTree) (s : T.Source) : T.X ≃ ((T.noExtra).flat s).Node :=
  ⟨Sum.inl,fun z => z.elim id Empty.elim,fun _ => rfl,fun z => by cases z with
    | inl _ => rfl
    | inr j => exact j.elim⟩

/-- All signed rooted trees with a source root and at most one backward
child at every vertex embed at the original cutoff, for arbitrary size. -/
theorem paths_sumner (T : SignedTree) (s : T.Source) (paths : T.Paths)
    (n2 : 2≤Fintype.card T.X) {V : Type} [Fintype V] (R : V → V → Prop)
    (ht : Tournament R) (room : 2*Fintype.card T.X-2≤Fintype.card V) :
    ∃ f : T.X ↪ V, ∀ u v, T.Arc u v → R (f u) (f v) := by
  classical
  apply T.noExtra.at_sumner s _ n2 _ R ht room
  · intro h
    have small := T.path_tips paths h
    have card := Fintype.card_le_of_injective _ (T.noExtra.incl s h).injective
    omega
  · simpa [noExtra] using T.support_exists s n2

end SumnerLocal.ThreeArmBounds.SignedTree
