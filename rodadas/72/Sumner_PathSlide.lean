import Sumner_MatchingLoss

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange
open Finset MixedBrooms.Attachment.Graft
open scoped Classical
variable {H L V : Type} [Fintype H] [Fintype V]

noncomputable def board (R : V → V → Prop) (p : L → H) (s : L → Bool) (f : H ↪ V) (i : L) :=
  candidates R (free f) (s i) (f (p i))

/-- Rank measures actual edge-preserving partial extensions by labelled leaves. -/
theorem partial_iff [Fintype L] (D : H → H → Prop) (R : V → V → Prop)
    (p : L → H) (s : L → Bool) (f : H ↪ V) (body : ∀ i j, D i j → R (f i) (f j)) (k : ℕ) :
    k ≤ rank (board R p s f) ↔ ∃ idx : Fin k ↪ L, Extends D R (p ∘ idx) (s ∘ idx) f := by
  classical
  rw [← matches_iff]
  constructor
  · rintro ⟨idx,v,ok⟩
    refine ⟨idx,(fixed_iff _ _ _ _ _ body).mpr ?_⟩
    exact (all_card_le_biUnion_card_iff_existsInjective' _).mpr ⟨v,v.injective,ok⟩
  · rintro ⟨idx,ext⟩
    have hall := (fixed_iff _ _ _ _ _ body).mp ext
    obtain ⟨v,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp hall
    exact ⟨idx,⟨v,inj⟩,ok⟩

/-- atSite hole is a placeholder. Every other value is an occupied core site. -/
structure Gap (H V : Type) where
  atSite : H ↪ V
  hole : H

namespace Gap
variable (G : Gap H V)
noncomputable def room : Finset V := univ.filter (fun z => ∀ i, i ≠ G.hole → G.atSite i ≠ z)

theorem in_room (z : V) : z ∈ G.room ↔ ∀ i, i ≠ G.hole → G.atSite i ≠ z := by
  classical simp [room]

noncomputable def options (R : V → V → Prop) (p : L → H) (s : L → Bool) (i : L) :=
  candidates R G.room (s i) (G.atSite (p i))

def Sound (D : H → H → Prop) (R : V → V → Prop) : Prop :=
  ∀ i j, i ≠ G.hole → j ≠ G.hole → D i j → R (G.atSite i) (G.atSite j)

def CanClose (D : H → H → Prop) (R : V → V → Prop) (z : V) : Prop :=
  z ∈ G.room ∧ (∀ j, j ≠ G.hole → D G.hole j → R z (G.atSite j)) ∧
    (∀ i, i ≠ G.hole → D i G.hole → R (G.atSite i) z)

noncomputable def close (z : V) (hz : z ∈ G.room) : H ↪ V where
  toFun := fun i => if i=G.hole then z else G.atSite i
  inj' := by
    intro i j h
    by_cases hi : i=G.hole <;> by_cases hj : j=G.hole <;> simp [hi,hj] at h
    · exact hi.trans hj.symm
    · exact False.elim ((G.in_room z).mp hz j hj h.symm)
    · exact False.elim ((G.in_room z).mp hz i hi h)
    · exact h

theorem close_here (z : V) (hz : z ∈ G.room) : G.close z hz G.hole=z := by simp [close]
theorem close_there (z : V) (hz : z ∈ G.room) {i : H} (hi : i ≠ G.hole) :
    G.close z hz i=G.atSite i := by simp [close,hi]

theorem close_edges (D : H → H → Prop) (R : V → V → Prop) (irr : ∀ i, ¬ D i i)
    (good : G.Sound D R) {z : V} (ok : G.CanClose D R z) :
    ∀ i j, D i j → R (G.close z ok.1 i) (G.close z ok.1 j) := by
  intro i j ij
  by_cases hi : i=G.hole <;> by_cases hj : j=G.hole
  · subst i; subst j; exact False.elim (irr _ ij)
  · subst i; rw [close_here,close_there _ _ _ hj]; exact ok.2.1 _ hj ij
  · subst j; rw [close_there _ _ _ hi,close_here]; exact ok.2.2 _ hi ij
  · rw [close_there _ _ _ hi,close_there _ _ _ hj]; exact good _ _ hi hj ij

theorem free_close {z : V} (hz : z ∈ G.room) (v : V) :
    v ∈ free (G.close z hz) ↔ v ≠ z ∧ v ∈ G.room := by
  rw [mem_free,in_room]
  constructor
  · intro h
    exact ⟨by simpa [close_here] using (h G.hole).symm,
      fun i hi => by simpa only [close_there _ _ _ hi] using h i⟩
  · rintro ⟨vz,rest⟩ i
    by_cases hi : i=G.hole
    · subst i; rw [close_here]; exact vz.symm
    · rw [close_there _ _ _ hi]; exact rest _ hi

theorem close_board (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (leafless : ∀ i, p i ≠ G.hole) {z : V} (hz : z ∈ G.room) :
    board R p s (G.close z hz) = drop (G.options R p s) z := by
  funext i; ext v
  simp only [board,options,mem_drop,mem_candidates,close_there _ _ _ (leafless i),free_close]
  exact and_assoc

/-- Put the missing vertex into w's previous position and leave w unplaced. -/
noncomputable def pass (w : H) : Gap H V :=
  ⟨(Equiv.swap G.hole w).toEmbedding.trans G.atSite,w⟩

theorem pass_old (w : H) : (G.pass w).atSite G.hole=G.atSite w := by simp [pass]
theorem pass_kept (w : H) {i : H} (hi : i ≠ G.hole) (hw : i ≠ w) :
    (G.pass w).atSite i=G.atSite i := by simp [pass,Equiv.swap_apply_of_ne_of_ne hi hw]

theorem room_pass (w : H) : (G.pass w).room=G.room := by
  classical
  ext v
  rw [in_room,in_room]
  change (∀ i, i ≠ w → G.atSite (Equiv.swap G.hole w i) ≠ v) ↔ _
  constructor
  · intro h i hi
    have ne : Equiv.swap G.hole w i ≠ w := by
      intro eq
      exact hi ((Equiv.swap G.hole w).injective (eq.trans (Equiv.swap_apply_left _ _).symm))
    simpa using h (Equiv.swap G.hole w i) ne
  · intro h i hi
    apply h
    intro eq
    exact hi ((Equiv.swap G.hole w).injective (eq.trans (Equiv.swap_apply_right _ _).symm))

theorem options_pass (R : V → V → Prop) (p : L → H) (s : L → Bool) (w : H)
    (old : ∀ i, p i ≠ G.hole) (new : ∀ i, p i ≠ w) :
    (G.pass w).options R p s=G.options R p s := by
  funext i; simp only [options,room_pass,pass_kept _ _ (old i) (new i)]

end Gap

noncomputable abbrev startSlide (f : H ↪ V) (b c : H) := (Gap.mk f b).pass c

/-- Start from a full core f. Move b to the old c, then choose a new site for c.
The leaf parents need not be homogeneous; only c has to carry no leaves. -/
theorem slide [Fintype L] (D : H → H → Prop) (R : V → V → Prop)
    (p : L → H) (s : L → Bool) (f : H ↪ V) (b c : H) (ne : b ≠ c)
    (irr : ∀ i, ¬ D i i) (leafless : ∀ j, p j ≠ c)
    (legal : (startSlide f b c).Sound D R) {z : V} (dest : (startSlide f b c).CanClose D R z) :
    ∃ g : H ↪ V, (∀ i j, D i j → R (g i) (g j)) ∧ g b=f c ∧ g c=z ∧
      (∀ i, i ≠ b → i ≠ c → g i=f i) ∧
      board R p s g=drop ((startSlide f b c).options R p s) z ∧
      rank ((startSlide f b c).options R p s) ≤ rank (board R p s g)+1 := by
  let S := (Gap.mk f b).pass c
  have boardEq := S.close_board R p s leafless dest.1
  refine ⟨S.close z dest.1,S.close_edges D R irr legal dest,?_,S.close_here _ _,?_,boardEq,?_⟩
  · exact (S.close_there _ _ ne).trans ((Gap.mk f b).pass_old c)
  · intro i ib ic; exact (S.close_there _ _ ic).trans ((Gap.mk f b).pass_kept _ ib ic)
  · rw [boardEq]; exact (delete_bounds _ _).1

/-- A relay b -> old c, c -> old d is impossible if c is a source or a sink
on the three-vertex path b-c-d in the old core. -/
theorem no_slide_through_turn (D : H → H → Prop) (R : V → V → Prop)
    (ht : MixedBrooms.Tournament R) (f g : H ↪ V)
    (before : ∀ i j, D i j → R (f i) (f j)) (after : ∀ i j, D i j → R (g i) (g j))
    (b c d : H) (turn : (D c b ∧ D c d) ∨ (D b c ∧ D d c))
    (first : g b=f c) : g c ≠ f d := by
  intro second
  rcases turn with ⟨cb,cd⟩|⟨bc,dc⟩
  · have edge := after c b cb; rw [first,second] at edge
    exact ((ht _ _).mp (before c d cd)).2 edge
  · have edge := after b c bc; rw [first,second] at edge
    exact ((ht _ _).mp (before d c dc)).2 edge

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange
