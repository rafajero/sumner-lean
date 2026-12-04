import Sumner_UnequalStars

namespace SumnerLocal.ThreeArmBounds.SubdividedStar
open Finset MixedBrooms
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical
variable {V : Type} [Fintype V]

/-- The two centers are joined by x → z → y. All leaves are private. -/
def Present (R : V → V → Prop) (a b : ℕ) : Prop :=
  ∃ x z y : V, x ≠ y ∧ R x z ∧ R z y ∧ ∃ L I : Finset V,
    L.card=a ∧ I.card=b ∧ Disjoint L I ∧
    (∀ t ∈ L, R x t ∧ t≠z ∧ t≠y) ∧ (∀ t ∈ I, R t y ∧ t≠z ∧ t≠x)

theorem swap {R : V → V → Prop} {a b : ℕ} : Present (rev R) b a → Present R a b := by
  rintro ⟨y,z,x,ne,zy,xz,I,L,ci,cl,dis,hi,hl⟩
  exact ⟨x,z,y,ne.symm,xz,zy,L,I,cl,ci,dis.symm,hl,hi⟩

private theorem high (R : V → V → Prop) (ht : Tournament R) (S : Finset V) (k : ℕ)
    (room : 2*k-1 < S.card) : ∃ x ∈ S, k ≤ (S.filter (R x)).card := by
  obtain ⟨x,hx,_,d⟩ := Attachment.degrees_on R ht S 0 k (by simpa using room)
  exact ⟨x,hx,d⟩

/-- Fix the centers and the middle, then allocate two disjoint sets of leaves. -/
theorem from_pools {R : V → V → Prop} {a b : ℕ} {x z y : V} (ne : x≠y)
    (xz : R x z) (zy : R z y) (A B : Finset V) (ca : a ≤ A.card) (cb : a+b ≤ B.card)
    (left : ∀ t ∈ A, R x t ∧ t≠z ∧ t≠y) (right : ∀ t ∈ B, R t y ∧ t≠z ∧ t≠x) :
    Present R a b := by
  classical
  obtain ⟨L,inA,cl⟩ := le_card_iff_exists_subset_card.mp ca
  have rem := le_card_sdiff L B
  rw [cl] at rem
  obtain ⟨I,free,ci⟩ := le_card_iff_exists_subset_card.mp (show b ≤ (B \ L).card by omega)
  exact ⟨x,z,y,ne,xz,zy,L,I,cl,ci,disjoint_left.mpr (fun _ l i => (mem_sdiff.mp (free i)).2 l),
    fun t h => left t (inA h),fun t h => right t (mem_sdiff.mp (free h)).1⟩

private theorem large_in (R : V → V → Prop) (ht : Tournament R) {a b : ℕ}
    (ab : a≤b) (y : V) (room : a+b+2 ≤ (nb (rev R) y).card) : Present R a b := by
  classical
  let S := nb (rev R) y
  have cs : a+b+2 ≤ S.card := room
  obtain ⟨x,xs,degree⟩ := high R ht S (a+1) (by omega)
  let U := S.filter (R x)
  change a+1 ≤ U.card at degree
  obtain ⟨z,zu⟩ := card_pos.mp (show 0 < U.card by omega)
  have pred (t : V) (h : t ∈ S) : R t y := (mem_nb (rev R) y t).mp h
  obtain ⟨zs,xz⟩ := mem_filter.mp zu
  have second := pred_card_le_card_erase (s:=S.erase x) (a:=z)
  rw [card_erase_of_mem xs] at second
  apply from_pools ((ht _ _).mp (pred x xs)).1 xz (pred z zs) (U.erase z) ((S.erase x).erase z)
  · rw [card_erase_of_mem zu]; omega
  · omega
  · intro t h
    obtain ⟨tz,u⟩ := mem_erase.mp h
    obtain ⟨ts,xt⟩ := mem_filter.mp u
    exact ⟨xt,tz,((ht _ _).mp (pred t ts)).1⟩
  · intro t h
    obtain ⟨tz,u⟩ := mem_erase.mp h
    obtain ⟨tx,ts⟩ := mem_erase.mp u
    exact ⟨pred t ts,tz,tx⟩

private theorem ordered (R : V → V → Prop) (ht : Tournament R) {a b : ℕ}
    (ab : a≤b) (nonempty : 0<b) (room : 2*(a+b)+2 ≤ Fintype.card V) : Present R a b := by
  classical
  by_cases large : ∃ y, a+b+2 ≤ (nb (rev R) y).card
  · obtain ⟨y,dy⟩ := large; exact large_in R ht ab y dy
  have cap (w : V) : (nb (rev R) w).card ≤ a+b+1 := by
    have small := Nat.lt_of_not_le (fun h => large ⟨w,h⟩)
    omega
  obtain ⟨y,_,dy⟩ := high (rev R) (tournament_reverse ht) univ (a+b+1) (by rw [card_univ]; omega)
  let S := nb (rev R) y
  let B := nb R y
  have cs : a+b+1 ≤ S.card := dy
  have many (w : V) : a+b ≤ (nb R w).card := by
    have := RootDegrees.degree_total R ht w
    have := cap w
    omega
  have pred (t : V) (m : t ∈ S) : R t y := (mem_nb (rev R) y t).mp m
  have succ (t : V) (m : t ∈ B) : R y t := (mem_nb R y t).mp m
  have apart {u v : V} (us : u∈S) (vb : v∈B) : u≠v := by
    intro eq; exact ((ht _ _).mp (pred u us)).2 (eq ▸ succ v vb)
  by_cases cross : ∃ x ∈ B, ∃ z ∈ S, R x z
  · obtain ⟨x,xb,z,zs,xz⟩ := cross
    have yx := succ x xb
    apply from_pools ((ht _ _).mp yx).1.symm xz (pred z zs) ((nb R x).erase z) (S.erase z)
    · have left := pred_card_le_card_erase (s:=nb R x) (a:=z)
      have := many x; omega
    · rw [card_erase_of_mem zs]; omega
    · intro t m
      obtain ⟨tz,tm⟩ := mem_erase.mp m
      have xt := (mem_nb R x t).mp tm
      exact ⟨xt,tz,fun e => ((ht _ _).mp yx).2 (e ▸ xt)⟩
    · intro t m
      obtain ⟨tz,ts⟩ := mem_erase.mp m
      exact ⟨pred t ts,tz,apart ts xb⟩
  · have cut {u v : V} (us : u∈S) (vb : v∈B) : R u v :=
      (ht u v).mpr ⟨apart us vb,fun vu => cross ⟨v,vb,u,us,vu⟩⟩
    obtain ⟨x,xs,dx⟩ := high R ht S a (by omega)
    obtain ⟨v,vb⟩ := card_pos.mp (show 0 < B.card from (by
      change 0 < (nb R y).card; have := many y; omega))
    apply from_pools (apart xs vb) (pred x xs) (succ v vb) (S.filter (R x)) (S.erase x) dx
    · rw [card_erase_of_mem xs]; omega
    · intro t m
      obtain ⟨ts,xt⟩ := mem_filter.mp m
      exact ⟨xt,((ht _ _).mp (pred t ts)).1,apart ts vb⟩
    · intro t m
      obtain ⟨tx,ts⟩ := mem_erase.mp m
      exact ⟨cut ts vb,((ht _ _).mp (pred t ts)).1,tx⟩

/-- Uniform bound 2n−4 for n=a+b+3≥4. Either side may have zero leaves. -/
theorem two_saved (R : V → V → Prop) (ht : Tournament R) (a b : ℕ) (positive : 0<a+b)
    (room : 2*(a+b)+2 ≤ Fintype.card V) : Present R a b := by
  rcases le_total a b with ab|ba
  · exact ordered R ht ab (by omega) room
  · exact swap (ordered (rev R) (tournament_reverse ht) ba (by omega) (by omega))

end SumnerLocal.ThreeArmBounds.SubdividedStar
