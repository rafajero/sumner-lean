import Sumner_FullRelocation

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.FixedSlot
open Finset MixedBrooms.Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels
open scoped Classical
variable {I H V : Type}

/-- A matching saturating the indicated row type. -/
def Fits (t : I → Finset V) := ∃ h : I ↪ V, ∀ j, h j ∈ t j

/-- A saturating matching with the specified row at the specified site. -/
def Uses (t : I → Finset V) (l : I) (x : V) :=
  ∃ h : I ↪ V, (∀ j, h j ∈ t j) ∧ h l = x

/-- An actual extension with one prescribed labelled leaf. -/
def AtLeaf (D : H → H → Prop) (R : V → V → Prop) (p : I → H) (s : I → Bool)
    (g : H ↪ V) (l : I) (x : V) :=
  ∃ h : H ⊕ I ↪ V, (∀ i, h (.inl i) = g i) ∧
    (∀ i j, WithLeaves D p s i j → R (h i) (h j)) ∧ h (.inr l) = x

/-- The single prescribed edge is feasible exactly when the rest can be
matched after its endpoint is removed from every remaining row. -/
theorem uses_iff (t : I → Finset V) (l : I) (x : V) :
    Uses t l x ↔ x ∈ t l ∧ Fits (fun j : {i : I // i ≠ l} => drop t x j.1) := by
  classical
  constructor
  · rintro ⟨h,ok,atX⟩
    refine ⟨atX ▸ ok l,⟨(Function.Embedding.subtype _).trans h,?_⟩⟩
    intro j
    exact (mem_drop _ _ _ _).mpr ⟨fun eq => j.2 (h.injective (eq.trans atX.symm)),ok j⟩
  · rintro ⟨hx,h,ok⟩
    have away (j) : h j ≠ x := ((mem_drop _ _ _ _).mp (ok j)).1
    let f (j : I) := if hj : j = l then x else h ⟨j,hj⟩
    have inj : Function.Injective f := by
      intro a b eq
      by_cases ha : a = l <;> by_cases hb : b = l
      · exact ha.trans hb.symm
      · exact False.elim (away ⟨b,hb⟩ (by simpa [f,ha,hb] using eq.symm))
      · exact False.elim (away ⟨a,ha⟩ (by simpa [f,ha,hb] using eq))
      · have same : (⟨a,ha⟩ : {i : I // i ≠ l}) = ⟨b,hb⟩ := h.injective (by simpa only [f,dif_neg ha,dif_neg hb] using eq)
        exact congrArg Subtype.val same
    refine ⟨⟨f,inj⟩,?_,by simp [f]⟩
    intro j
    by_cases eq : j = l
    · subst j; simpa [f] using hx
    · simpa [f,eq] using ((mem_drop _ _ _ _).mp (ok ⟨j,eq⟩)).2

/-- Realize the same labelled assignment in the original tree language. -/
theorem atLeaf_iff [Fintype H] [Fintype V] (D : H → H → Prop) (R : V → V → Prop)
    (p : I → H) (s : I → Bool) (g : H ↪ V) (body : ∀ a b, D a b → R (g a) (g b))
    (l : I) (x : V) : AtLeaf D R p s g l x ↔ Uses (board R p s g) l x := by
  constructor
  · rintro ⟨h,fixes,edges,slot⟩
    refine ⟨⟨fun i => h (.inr i),fun _ _ eq => Sum.inr.inj (h.injective eq)⟩,?_,slot⟩
    intro j
    apply (mem_candidates _ _ _ _ _).mpr
    refine ⟨(mem_free _ _).mpr (fun i eq => Sum.noConfusion (h.injective ((fixes i).trans eq))),?_⟩
    cases d : s j with
    | false => simpa only [orient,Bool.false_eq_true,if_false,fixes] using (edges (.inr j) (.inl (p j)) ⟨rfl,d⟩)
    | true => simpa only [orient,if_true,fixes] using edges (.inl (p j)) (.inr j) ⟨rfl,d⟩
  · rintro ⟨v,ok,slot⟩
    have good j := (mem_candidates _ _ _ _ _).mp (ok j)
    let h := combine g v (fun i j => (mem_free _ _).mp (good j).1 i)
    refine ⟨h,fun _ => rfl,?_,slot⟩
    rintro (u|i) (v'|j) edge
    · exact body u v' edge
    · obtain ⟨rfl,dir⟩ := edge
      simpa only [dir,orient,if_true] using (good j).2
    · obtain ⟨rfl,dir⟩ := edge
      simpa only [dir,orient,Bool.false_eq_true,if_false] using (good i).2
    · exact edge.elim

/-- Once q moves to a different legal destination, its old site is free.
One incident leaf can be pinned there in precisely the orientation allowed
by z and x, subject to matching the remaining leaves off x. -/
theorem vacated_iff [Fintype H] [Fintype V] (G : Gap H V) (D : H → H → Prop)
    (R : V → V → Prop) (p : I → H) (s : I → Bool) (l : I) (parent : p l = G.hole)
    (irr : ∀ i, ¬D i i) (sound : G.Sound D R) {z : V} (legal : G.CanClose D R z)
    (moved : z ≠ G.atSite G.hole) :
    let g := G.close z legal.1
    let x := G.atSite G.hole
    AtLeaf D R p s g l x ↔ orient R (s l) z x ∧
      Fits (fun j : {i : I // i ≠ l} => drop (board R p s g) x j.1) := by
  dsimp only
  rw [atLeaf_iff D R p s _ (G.close_edges D R irr sound legal),uses_iff]
  have old : G.atSite G.hole ∈ free (G.close z legal.1) :=
    (G.free_close legal.1 _).mpr ⟨moved.symm,(G.in_room _).mpr (fun _ h eq => h (G.atSite.injective eq))⟩
  simp only [board,mem_candidates,parent,G.close_here,old,true_and]

/-- Every peer in the chosen orientation remains available except the pinned label. -/
theorem remaining_count [Fintype I] (p : I → H) (s : I → Bool) (l : I) (q : H)
    (d : Bool) (parent : p l = q) :
    (MixedParent.group p s q d).card =
      ((MixedParent.group p s q d).erase l).card + (if s l = d then 1 else 0) := by
  classical
  by_cases dir : s l = d
  · have h : l ∈ MixedParent.group p s q d := by simp [MixedParent.group,parent,dir]
    have pos := card_pos.mpr ⟨l,h⟩
    rw [card_erase_of_mem h,if_pos dir]
    omega
  · have h : l ∉ MixedParent.group p s q d := by simp [MixedParent.group,parent,dir]
    simp [dir,erase_eq_of_not_mem h]

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.FixedSlot
