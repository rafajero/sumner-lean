import Sumner_DoubleStar

namespace SumnerLocal.ThreeArmBounds.DoubleStar
open Finset MixedBrooms
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical
variable {V : Type} [Fintype V]

/-- Antidirected double star: x sends to its a private leaves and to y;
    y receives from its b private leaves. -/
def PresentAB (R : V → V → Prop) (a b : ℕ) : Prop := ∃ x y : V, ∃ L I : Finset V,
  R x y ∧ L.card = a ∧ I.card = b ∧ Disjoint L I ∧
    (∀ z ∈ L, R x z ∧ z ≠ y) ∧ (∀ z ∈ I, R z y ∧ z ≠ x)

theorem balanced (R : V → V → Prop) (a : ℕ) : PresentAB R a a ↔ Present R a := Iff.rfl

theorem swap {R : V → V → Prop} {a b : ℕ} : PresentAB (rev R) b a → PresentAB R a b := by
  rintro ⟨y,x,I,L,xy,ci,cl,dis,hi,hl⟩
  exact ⟨x,y,L,I,xy,cl,ci,dis.symm,hl,hi⟩

private theorem high_on (R : V → V → Prop) (ht : Tournament R) (S : Finset V) (k : ℕ)
    (enough : 2*k-1 < S.card) : ∃ x ∈ S, k ≤ (S.filter (R x)).card := by
  obtain ⟨x,hx,_,degree⟩ := Attachment.degrees_on R ht S 0 k (by simpa using enough)
  exact ⟨x,hx,degree⟩

private theorem pools {R : V → V → Prop} {a b : ℕ} {x y : V} (xy : R x y)
    (L I : Finset V) (cl : a ≤ L.card) (ci : b ≤ I.card) (dis : Disjoint L I)
    (hl : ∀ z ∈ L, R x z ∧ z ≠ y) (hi : ∀ z ∈ I, R z y ∧ z ≠ x) : PresentAB R a b := by
  obtain ⟨L',sl,el⟩ := le_card_iff_exists_subset_card.mp cl
  obtain ⟨I',si,ei⟩ := le_card_iff_exists_subset_card.mp ci
  exact ⟨x,y,L',I',xy,el,ei,dis.mono sl si,fun z h => hl z (sl h),fun z h => hi z (si h)⟩

/-- When a ≤ b, a vertex with a+b+1 predecessors accommodates both sets inside
    its in-neighborhood after choosing an internal out-star. -/
private theorem from_high_in (R : V → V → Prop) (ht : Tournament R) {a b : ℕ} (ab : a ≤ b)
    (y : V) (large : a+b+1 ≤ (nb (rev R) y).card) : PresentAB R a b := by
  classical
  let S := nb (rev R) y
  have enough : a+b+1 ≤ S.card := large
  obtain ⟨x,hx,dx⟩ := high_on R ht S a (by omega)
  obtain ⟨L,sl,cl⟩ := le_card_iff_exists_subset_card.mp dx
  have count := le_card_sdiff L (S.erase x)
  rw [card_erase_of_mem hx,cl] at count
  refine pools ((mem_nb (rev R) y x).mp hx) L ((S.erase x) \ L) cl.ge (by omega) ?_ ?_ ?_
  · exact disjoint_left.mpr (fun z zl zi => (mem_sdiff.mp zi).2 zl)
  · intro z hz
    obtain ⟨sz,xz⟩ := mem_filter.mp (sl hz)
    exact ⟨xz,((ht z y).mp ((mem_nb (rev R) y z).mp sz)).1⟩
  · intro z hz
    obtain ⟨zx,sz⟩ := mem_erase.mp (mem_sdiff.mp hz).1
    exact ⟨(mem_nb (rev R) y z).mp sz,zx⟩

/-- At Sumner's bound even a degenerate side (zero private leaves) is allowed. -/
theorem sumner_bound (R : V → V → Prop) (ht : Tournament R) (a b : ℕ)
    (room : 2*(a+b)+2 ≤ Fintype.card V) : PresentAB R a b := by
  have ordered (E : V → V → Prop) (law : Tournament E) (i j : ℕ) (ij : i ≤ j)
      (fit : 2*(i+j)+2 ≤ Fintype.card V) : PresentAB E i j := by
    obtain ⟨y,_,dy⟩ := high_on (rev E) (tournament_reverse law) univ (i+j+1)
      (by rw [card_univ]; omega)
    exact from_high_in E law ij y dy
  rcases le_total a b with ab | ba
  · exact ordered R ht a b ab room
  · exact swap (ordered (rev R) (tournament_reverse ht) b a ba (by omega))

/-- One external successor z lets the left center use at most a−1 of the
    right center's potential leaves, even with only a+b predecessors. -/
private theorem crossing {R : V → V → Prop} {a b : ℕ} (pa : 1 ≤ a) {x y z : V}
    (S : Finset V) (incoming : ∀ t ∈ S, R t y) (hx : x ∈ S) (hz : z ∉ S)
    (zy : z ≠ y) (xz : R x z) (cs : a+b ≤ S.card) (dx : a+1 ≤ (nb R x).card) :
    PresentAB R a b := by
  classical
  let A := ((nb R x).erase y).erase z
  have first := pred_card_le_card_erase (s := nb R x) (a := y)
  have second := pred_card_le_card_erase (s := (nb R x).erase y) (a := z)
  obtain ⟨L,sl,cl⟩ := le_card_iff_exists_subset_card.mp (show a-1 ≤ A.card by dsimp [A]; omega)
  have no : z ∉ L := fun h => (mem_erase.mp (sl h)).1 rfl
  have count := le_card_sdiff L (S.erase x)
  rw [card_erase_of_mem hx,cl] at count
  refine pools (incoming x hx) (insert z L) ((S.erase x) \ L) ?_ (by omega) ?_ ?_ ?_
  · rw [card_insert_of_not_mem no,cl]; omega
  · apply disjoint_left.mpr
    intro t left right
    obtain ⟨ex,avoid⟩ := mem_sdiff.mp right
    rcases mem_insert.mp left with rfl | old
    · exact hz (mem_erase.mp ex).2
    · exact avoid old
  · intro t membership
    rcases mem_insert.mp membership with rfl | old
    · exact ⟨xz,zy⟩
    · obtain ⟨ty,succ⟩ := mem_erase.mp (mem_erase.mp (sl old)).2
      exact ⟨(mem_nb R x t).mp succ,ty⟩
  · intro t membership
    obtain ⟨tx,ts⟩ := mem_erase.mp (mem_sdiff.mp membership).1
    exact ⟨incoming t ts,tx⟩

/-- If the opposite cut is complete, choose new centers on opposite sides.
    One predecessor inside S covers the case where the smaller side has one leaf. -/
private theorem complete_cut (R : V → V → Prop) (ht : Tournament R) {a b : ℕ}
    (pa : 1 ≤ a) (pb : 2 ≤ b) (S B : Finset V) (cs : a+b ≤ S.card)
    (cb : a+b-1 ≤ B.card) (dis : Disjoint S B) (cut : ∀ u ∈ B, ∀ v ∈ S, R u v) :
    PresentAB R a b := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨y,hy,dy⟩ := high_on (rev R) (tournament_reverse ht) S 1 (by omega)
  obtain ⟨w,wm⟩ := card_pos.mp (show 0 < (S.filter ((rev R) y)).card from dy)
  obtain ⟨ws,wy⟩ := mem_filter.mp wm
  have wb : w ∉ B := fun h => disjoint_left.mp dis ws h
  have wx : w ≠ x := fun eq => wb (eq ▸ hx)
  have sep (t : V) (hs : t ∈ S) (hb : t ∈ B) : False := disjoint_left.mp dis hs hb
  have left := pred_card_le_card_erase (s := S.erase y) (a := w)
  rw [card_erase_of_mem hy] at left
  refine pools (cut x hx y hy) ((S.erase y).erase w) (insert w (B.erase x)) (by omega) ?_ ?_ ?_ ?_
  · rw [card_insert_of_not_mem (fun h => wb (mem_erase.mp h).2),card_erase_of_mem hx]; omega
  · apply disjoint_left.mpr
    intro t lt rt
    obtain ⟨tw,er⟩ := mem_erase.mp lt
    rcases mem_insert.mp rt with eq | v
    · exact tw eq
    · exact sep t (mem_erase.mp er).2 (mem_erase.mp v).2
  · intro t h
    obtain ⟨ty,ts⟩ := mem_erase.mp (mem_erase.mp h).2
    exact ⟨cut x hx t ts,ty⟩
  · intro t h
    rcases mem_insert.mp h with rfl | other
    · exact ⟨wy,wx⟩
    · obtain ⟨tx,tb⟩ := mem_erase.mp other
      exact ⟨cut t tb y hy,tx⟩

private theorem ordered_saving (R : V → V → Prop) (ht : Tournament R) {a b : ℕ}
    (pa : 1 ≤ a) (pb : 2 ≤ b) (ab : a ≤ b) (room : 2*(a+b) ≤ Fintype.card V) :
    PresentAB R a b := by
  classical
  by_cases large : ∃ y, a+b+1 ≤ (nb (rev R) y).card
  · obtain ⟨y,dy⟩ := large
    exact from_high_in R ht ab y dy
  have cap (v : V) : (nb (rev R) v).card < a+b+1 := Nat.lt_of_not_le (fun e => large ⟨v,e⟩)
  obtain ⟨y,_,dy⟩ := high_on (rev R) (tournament_reverse ht) univ (a+b) (by rw [card_univ]; omega)
  let S := nb (rev R) y
  let B := nb R y
  have cs : a+b ≤ S.card := dy
  have cb : a+b-1 ≤ B.card := by
    have := cap y
    have := RootDegrees.degree_total R ht y
    dsimp [B]; omega
  have incoming (t : V) (h : t ∈ S) : R t y := (mem_nb (rev R) y t).mp h
  have dis : Disjoint S B := disjoint_left.mpr (fun z zs zb =>
    ((ht z y).mp (incoming z zs)).2 ((mem_nb R y z).mp zb))
  by_cases cross : ∃ x ∈ S, ∃ z ∈ B, R x z
  · obtain ⟨x,hx,z,zb,xz⟩ := cross
    have dx := RootDegrees.degree_total R ht x
    have bound := cap x
    exact crossing pa S incoming hx (fun zs => disjoint_left.mp dis zs zb)
      ((ht y z).mp ((mem_nb R y z).mp zb)).1.symm xz cs (by omega)
  · apply complete_cut R ht pa pb S B cs cb dis
    intro z zb x xs
    apply (ht z x).mpr
    exact ⟨fun eq => disjoint_left.mp dis xs (eq ▸ zb),fun xz => cross ⟨x,xs,z,zb,xz⟩⟩

/-- As soon as both sides are positive and one has at least two leaves,
    every tournament on 2(a+b) = 2n−4 or more vertices contains the double star. -/
private theorem two_saved_large (R : V → V → Prop) (ht : Tournament R) (a b : ℕ)
    (pa : 1 ≤ a) (pb : 1 ≤ b) (nontrivial : 2 ≤ max a b)
    (room : 2*(a+b) ≤ Fintype.card V) : PresentAB R a b := by
  rcases le_total a b with ab | ba
  · rw [max_eq_right ab] at nontrivial
    exact ordered_saving R ht pa nontrivial ab room
  · rw [max_eq_left ba] at nontrivial
    exact swap (ordered_saving (rev R) (tournament_reverse ht) pb nontrivial ba (by omega))

/-- The four-vertex antidirected path, the smallest two-sided case. -/
private theorem one_each (R : V → V → Prop) (ht : Tournament R) (room : 4 ≤ Fintype.card V) :
    PresentAB R 1 1 := by
  classical
  have witness {x y l i : V} (xy : R x y) (xl : R x l) (iy : R i y)
      (ly : l ≠ y) (ix : i ≠ x) (li : l ≠ i) : PresentAB R 1 1 := by
    exact ⟨x,y,{l},{i},xy,by simp,by simp,by simpa using li.symm,by simpa using And.intro xl ly,
      by simpa using And.intro iy ix⟩
  obtain ⟨y,_,dy⟩ := high_on (rev R) (tournament_reverse ht) univ 2 (by rw [card_univ]; omega)
  let S := nb (rev R) y
  have cs : 2 ≤ S.card := dy
  by_cases large : 3 ≤ S.card
  · exact from_high_in R ht le_rfl y large
  have total := RootDegrees.degree_total R ht y
  have small : (nb (rev R) y).card < 3 := Nat.lt_of_not_le large
  obtain ⟨t,tm⟩ := card_pos.mp (show 0 < (nb R y).card by omega)
  have yt := (mem_nb R y t).mp tm
  obtain ⟨x,hx,succ⟩ := high_on R ht S 1 (by omega)
  obtain ⟨z,zm⟩ := card_pos.mp (show 0 < (S.filter (R x)).card from succ)
  obtain ⟨zs,xz⟩ := mem_filter.mp zm
  have xy := (mem_nb (rev R) y x).mp hx
  have zy := (mem_nb (rev R) y z).mp zs
  have t_different (u : V) (edge : R u y) : t ≠ u := fun eq => ((ht _ _).mp edge).2 (eq ▸ yt)
  by_cases xt : R x t
  · exact witness xy xt zy ((ht _ _).mp yt).1.symm ((ht _ _).mp xz).1.symm (t_different z zy)
  by_cases zt : R z t
  · exact witness zy zt xy ((ht _ _).mp yt).1.symm ((ht _ _).mp xz).1 (t_different x xy)
  · exact witness xz xy ((ht t z).mpr ⟨t_different z zy,zt⟩)
      ((ht _ _).mp zy).1.symm (t_different x xy) ((ht _ _).mp yt).1

/-- Every antidirected double star with private leaves on both sides embeds
    already at 2n−4, for any pair of positive sizes. -/
theorem two_saved (R : V → V → Prop) (ht : Tournament R) (a b : ℕ)
    (pa : 1 ≤ a) (pb : 1 ≤ b) (room : 2*(a+b) ≤ Fintype.card V) : PresentAB R a b := by
  by_cases big : 2 ≤ max a b
  · exact two_saved_large R ht a b pa pb big room
  · have ha := le_max_left a b
    have hb := le_max_right a b
    obtain rfl : a = 1 := by omega
    obtain rfl : b = 1 := by omega
    exact one_each R ht room

end SumnerLocal.ThreeArmBounds.DoubleStar
