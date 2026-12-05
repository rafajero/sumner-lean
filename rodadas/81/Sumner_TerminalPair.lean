import Sumner_CriticalColumns

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TerminalPair
open Finset MixedBrooms.Attachment.Graft
open scoped Classical
variable {H L V : Type} [Fintype H] [Fintype L] [Fintype V]

/-- Only the two chosen core vertices are allowed to move. -/
def Agrees (f g : H ↪ V) (q r : H) := ∀ i, i≠q → i≠r → g i=f i

def Room (f : H ↪ V) (q r : H) (z : V) := ∀ i, i≠q → i≠r → f i≠z

def Legal (D : H → H → Prop) (R : V → V → Prop) (f : H ↪ V) :=
  ∀ i j, D i j → R (f i) (f j)

/-- Place q at z with r left as a hole. Swapping host labels supplies an
injective placeholder even when z is the former site of r. -/
noncomputable def gap (f : H ↪ V) (q r : H) (z : V) : Gap H V :=
  ⟨f.trans (Equiv.swap (f q) z).toEmbedding,r⟩

theorem parent_site (f : H ↪ V) (q r : H) (z : V) : (gap f q r z).atSite q=z := by
  classical simp [gap]

theorem fixed_site (f : H ↪ V) {q r : H} {z : V} (room : Room f q r z)
    {i : H} (iq : i≠q) (ir : i≠r) : (gap f q r z).atSite i=f i :=
  Equiv.swap_apply_of_ne_of_ne (fun e => iq (f.injective e)) (room i iq ir)

theorem room_after (f : H ↪ V) {q r : H} (qr : q≠r) {z} (room : Room f q r z) (v : V) :
    v∈(gap f q r z).room ↔ Room f q r v ∧ z≠v := by
  rw [Gap.in_room]
  constructor
  · intro h
    exact ⟨fun i iq ir => (fixed_site f room iq ir) ▸ h i ir,
      (parent_site f q r z) ▸ h q qr⟩
  · rintro ⟨keep,ne⟩ i ir
    by_cases iq : i=q
    · subst i; rwa [parent_site]
    · rw [fixed_site f room iq ir]; exact keep i iq ir

theorem provisional_row (R : V → V → Prop) (p : L → H) (s : L → Bool) (f : H ↪ V)
    {q r : H} (qr : q≠r) (bare : ∀ l, p l≠r) {z} (room : Room f q r z) (l : L) (v : V) :
    v∈(gap f q r z).options R p s l ↔
    (Room f q r v ∧ z≠v) ∧ orient R (s l) (if p l=q then z else f (p l)) v := by
  classical
  rw [Gap.options,mem_candidates,room_after f qr room]
  by_cases h : p l=q
  · simp only [h,if_true,parent_site]
  · simp only [h,if_false,fixed_site f room h (bare l)]

theorem sound (D : H → H → Prop) (R : V → V → Prop) (f : H ↪ V) {q r : H}
    (terminal : ∀ i, D q i ∨ D i q → i=r) (body : Legal D R f)
    {z} (room : Room f q r z) : (gap f q r z).Sound D R := by
  intro i j ir jr edge
  have iq : i≠q := fun e => jr (terminal j (Or.inl (e ▸ edge)))
  have jq : j≠q := fun e => ir (terminal i (Or.inr (e ▸ edge)))
  rw [fixed_site f room iq ir,fixed_site f room jq jr]
  exact body i j edge

noncomputable def exits (D : H → H → Prop) (R : V → V → Prop)
    (f : H ↪ V) (q r : H) (z : V) := univ.filter ((gap f q r z).CanClose D R)

theorem mem_exits (D : H → H → Prop) (R : V → V → Prop)
    (f : H ↪ V) (q r : H) (z y : V) :
    y∈exits D R f q r z ↔ (gap f q r z).CanClose D R y := by classical simp [exits]

/-- Existence of an actual labelled extension with q at the prescribed site. -/
def Reaches (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (f : H ↪ V) (q r : H) (z : V) (k : ℕ) : Prop :=
  ∃ g : H ↪ V, Agrees f g q r ∧ g q=z ∧ Legal D R g ∧
    ∃ idx : Fin k ↪ L, Extends D R (p ∘ idx) (s ∘ idx) g

/-- Varying the neighbour includes every simultaneous pair move, including swaps. -/
theorem by_exit (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (f : H ↪ V) {q r : H} (qr : q≠r) (terminal : ∀ i, D q i ∨ D i q → i=r)
    (irr : ∀ i, ¬D i i) (body : Legal D R f) {z} (room : Room f q r z) (k : ℕ) :
    let G := gap f q r z
    Reaches D R p s f q r z k ↔ ∃ y, ∃ hy : G.CanClose D R y,
      k≤rank (board R p s (G.close y hy.1)) := by
  dsimp only
  let G := gap f q r z
  have stable (g : H ↪ V) (agree : Agrees f g q r) (atq : g q=z)
      (i : H) (ir : i≠r) : G.atSite i=g i := by
    by_cases iq : i=q
    · subst i; exact (parent_site f q r z).trans atq.symm
    · exact (fixed_site f room iq ir).trans (agree i iq ir).symm
  constructor
  · rintro ⟨g,agree,atq,edges,extended⟩
    have can : G.CanClose D R (g r) := by
      refine ⟨(G.in_room _).mpr ?_,?_,?_⟩
      · intro i ir; rw [stable g agree atq i ir]; exact fun e => ir (g.injective e)
      · intro j jr edge; rw [stable g agree atq j jr]; exact edges _ _ edge
      · intro i ir edge; rw [stable g agree atq i ir]; exact edges _ _ edge
    have same : G.close (g r) can.1=g := by
      ext i
      by_cases ir : i=r
      · subst i; exact G.close_here _ _
      · exact (G.close_there _ _ ir).trans (stable g agree atq i ir)
    refine ⟨g r,can,?_⟩
    change k≤rank (board R p s (G.close (g r) can.1))
    rw [same]
    exact (partial_iff D R p s g edges k).mpr extended
  · rintro ⟨y,can,high⟩
    let g := G.close y can.1
    have edges := G.close_edges D R irr (sound D R f terminal body room) can
    exact ⟨g,fun i iq ir => (G.close_there y can.1 ir).trans (fixed_site f room iq ir),
      (G.close_there y can.1 qr).trans (parent_site f q r z),edges,
      (partial_iff D R p s g edges k).mp high⟩

/-- When the neighbour also has leaves, the conditional four-score test at y is exact. -/
theorem mixed_iff (D : H → H → Prop) (R : V → V → Prop) (ht : MixedBrooms.Tournament R)
    (p : L → H) (s : L → Bool) (f : H ↪ V) {q r : H} (qr : q≠r)
    (terminal : ∀ i, D q i ∨ D i q → i=r) (irr : ∀ i, ¬D i i) (body : Legal D R f)
    {z} (room : Room f q r z) (k : ℕ) :
    let G := gap f q r z
    Reaches D R p s f q r z k ↔ ∃ y, ∃ hy : G.CanClose D R y,
      let U := free (G.close y hy.1)
      MixedParent.Enough (MixedParent.group p s r true).card (MixedParent.group p s r false).card k
        (drop (MixedParent.other (G.options R p s) p r) y)
        (candidates R U true y) (candidates R U false y) U := by
  dsimp only
  have move := by_exit D R p s f qr terminal irr body room k
  dsimp only at move
  rw [move]
  apply exists_congr
  intro y
  apply exists_congr
  intro hy
  let G := gap f q r z
  have h := MixedParent.threshold R ht p s (G.close y hy.1) G.hole k
  dsimp only at h
  rwa [MixedParent.other_close,G.close_here] at h

/-- For a neighbour with no attached leaves one provisional board handles all exits. -/
theorem leafless_iff (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (f : H ↪ V) {q r : H} (qr : q≠r) (terminal : ∀ i, D q i ∨ D i q → i=r)
    (irr : ∀ i, ¬D i i) (body : Legal D R f) (bare : ∀ l, p l≠r)
    {z} (room : Room f q r z) (k : ℕ) :
    let t := (gap f q r z).options R p s
    let Y := exits D R f q r z
    Reaches D R p s f q r z k ↔ k≤rank t ∧
      ∃ y∈Y, k<rank t ∨ y∉CriticalColumns.forced t := by
  dsimp only
  have move := by_exit D R p s f qr terminal irr body room k
  dsimp only at move
  rw [move]
  let G := gap f q r z
  have one {y} (hy : G.CanClose D R y) := G.close_board R p s bare hy.1
  constructor
  · rintro ⟨y,hy,high⟩
    rw [one hy,CriticalColumns.threshold] at high
    exact ⟨high.1,y,(mem_exits _ _ _ _ _ _ _).mpr hy,high.2⟩
  · rintro ⟨high,y,legal,tail⟩
    have hy := (mem_exits _ _ _ _ _ _ _).mp legal
    exact ⟨y,hy,(one hy).symm ▸ (CriticalColumns.threshold _ _ _).mpr ⟨high,tail⟩⟩

/-- Global optimality forces every legal neighbour into one canonical set in
each branch with a one-unit provisional gain. -/
theorem at_global_maximum (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (f : H ↪ V) {q r : H} (terminal : ∀ i, D q i ∨ D i q → i=r)
    (irr : ∀ i, ¬D i i) (body : Legal D R f) (bare : ∀ l, p l≠r)
    (maximum : ∀ g : H ↪ V, Legal D R g → rank (board R p s g)≤rank (board R p s f))
    {z} (room : Room f q r z) (feasible : (exits D R f q r z).Nonempty) :
    let t := (gap f q r z).options R p s
    let m := rank (board R p s f)
    rank t≤m+1 ∧ (rank t=m+1 → exits D R f q r z⊆CriticalColumns.forced t) := by
  dsimp only
  let G := gap f q r z
  apply (CriticalColumns.all_blocked _ _ _ feasible).mp
  intro y hy
  have can := (mem_exits _ _ _ _ _ _ _).mp hy
  have upper := maximum _ (G.close_edges D R irr (sound D R f terminal body room) can)
  rwa [G.close_board R p s bare can.1] at upper

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TerminalPair
