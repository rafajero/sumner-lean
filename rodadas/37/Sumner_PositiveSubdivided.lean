import Sumner_BalancedPivot

namespace SumnerLocal.ThreeArmBounds.SubdividedStar
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped BigOperators Classical

variable {V : Type} [Fintype V]

/-- An edge into a maximum-outdegree vertex lies on a directed triangle. -/
theorem triangle_at_max {R : V → V → Prop} (ht : Tournament R) {x y : V}
    (maximal : ∀ v, (nb R v).card ≤ (nb R x).card) (yx : R y x) :
    ∃ z, R x z ∧ R z y := by
  classical
  by_contra absent
  have sub : insert x (nb R x) ⊆ nb R y := by
    intro v h
    rcases mem_insert.mp h with rfl | h
    · exact (mem_nb R _ _).mpr yx
    · have xv := (mem_nb R _ _).mp h
      exact (mem_nb R _ _).mpr ((ht _ _).mpr
        ⟨fun e => ((ht _ _).mp yx).2 (e.symm ▸ xv),fun vy => absent ⟨v,xv,vy⟩⟩)
  have count := card_le_card sub
  have notmem : x ∉ nb R x := fun h => ((ht _ _).mp ((mem_nb R _ _).mp h)).1 rfl
  rw [card_insert_of_not_mem notmem] at count
  have := maximal y
  omega

private theorem large_out {R : V → V → Prop} (ht : Tournament R) {a b : ℕ}
    (ba : b ≤ a) (x : V) (room : a+b+2 ≤ (nb R x).card) : Present R a b := by
  classical
  let S := nb R x
  have cs : a+b+2 ≤ S.card := room
  obtain ⟨y,ys,dy,_⟩ := Attachment.degrees_on R ht S (b+1) 0 (by omega)
  let U := S.filter (fun v => R v y)
  change b+1 ≤ U.card at dy
  obtain ⟨z,zu⟩ := card_pos.mp (show 0<U.card by omega)
  obtain ⟨zs,zy⟩ := mem_filter.mp zu
  have out {v} (h : v∈S) := (mem_nb R x v).mp h
  have spare := pred_card_le_card_erase (s := S.erase y) (a := z)
  rw [card_erase_of_mem ys] at spare
  apply swap (R := R)
  apply from_pools (R := rev R) (x := y) (z := z) (y := x) ((ht _ _).mp (out ys)).1.symm zy (out zs) (U.erase z) ((S.erase y).erase z)
  · rw [card_erase_of_mem zu]; omega
  · omega
  · intro v h
    obtain ⟨vz,vu⟩ := mem_erase.mp h
    obtain ⟨vs,vy⟩ := mem_filter.mp vu
    exact ⟨vy,vz,((ht _ _).mp (out vs)).1.symm⟩
  · intro v h
    obtain ⟨vz,h'⟩ := mem_erase.mp h
    obtain ⟨vy,vs⟩ := mem_erase.mp h'
    exact ⟨out vs,vz,vy⟩

private theorem strict_sides {R : V → V → Prop} (ht : Tournament R) {a b : ℕ}
    (pos : 0<b) (lt : b<a) (size : Fintype.card V = 2*(a+b)+1) : Present R a b := by
  classical
  let k := a+b
  have orderV : Fintype.card V=2*k+1 := size
  let d := fun v => (nb R v).card
  have deg (v) : d v + (nb (rev R) v).card = 2*k := by
    have eq := RootDegrees.degree_total R ht v
    change d v + (nb (rev R) v).card + 1 = _ at eq
    omega
  obtain ⟨m,_,maximal⟩ := exists_max_image univ d
    (card_pos.mp (by rw [card_univ,orderV]; omega))
  have cap (v) : d v ≤ d m := maximal v (mem_univ _)
  by_cases large : k+2≤d m
  · exact large_out ht lt.le m large
  have left {x y z : V} (yx : R y x) (v) (h : v ∈ (nb R x).erase z) :
      R x v ∧ v≠z ∧ v≠y := by
    obtain ⟨vz,vm⟩ := mem_erase.mp h
    have xv := (mem_nb R _ _).mp vm
    exact ⟨xv,vz,fun e => ((ht _ _).mp yx).2 (e ▸ xv)⟩
  have right {x y z : V} (yx : R y x) (v) (h : v ∈ (nb (rev R) y).erase z) :
      R v y ∧ v≠z ∧ v≠x := by
    obtain ⟨vz,vm⟩ := mem_erase.mp h
    have vy : R v y := (mem_nb (rev R) _ _).mp vm
    exact ⟨vy,vz,fun e => ((ht _ _).mp yx).2 (e ▸ vy)⟩
  by_cases above : k<d m
  · have dm := deg m
    obtain ⟨y,ym⟩ := card_pos.mp (show 0<(nb (rev R) m).card by dsimp [k] at *; omega)
    have ym' : R y m := (mem_nb (rev R) _ _).mp ym
    obtain ⟨z,mz,zy⟩ := triangle_at_max ht cap ym'
    have first := pred_card_le_card_erase (s := nb (rev R) y) (a := z)
    have second := pred_card_le_card_erase (s := nb R m) (a := z)
    have dy := deg y
    have upper := cap y
    change (nb R m).card-1 ≤ _ at second
    change d m-1 ≤ _ at second
    apply swap (R := R)
    exact from_pools ((ht _ _).mp ym').1 zy mz _ _
      (by dsimp [k] at *; omega) (by dsimp [k] at *; omega) (right ym') (left ym')
  have regular (v) : d v=k := by
    have upper (i) (_ : i∈(univ : Finset V)) : d i≤k := le_trans (cap i) (by omega)
    by_contra ne
    have strict := sum_lt_sum upper ⟨v,mem_univ _,show d v<k by have := cap v; omega⟩
    simp only [sum_const,Nat.nsmul_eq_mul,card_univ,orderV] at strict
    have total := Pivot.internal_count R ht univ
    have eq : 2*(∑ i, d i) = (2*k+1)*(2*k) := by
      simpa [d,nb,Attachment.Turn.Labels.LeafSlots.nb,orderV] using total
    rw [show (2*k+1)*(2*k)=2*((2*k+1)*k) by ac_rfl] at eq
    omega
  have regin (v) : (nb (rev R) v).card=k := by have := regular v; have := deg v; omega
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp
    (show 1<(nb (rev R) m).card by rw [regin]; dsimp [k]; omega)
  have pair : ∃ x y, R y x ∧ R x m ∧ R y m := by
    have um : R u m := (mem_nb (rev R) _ _).mp hu
    have vm : R v m := (mem_nb (rev R) _ _).mp hv
    by_cases h : R u v
    · exact ⟨v,u,h,vm,um⟩
    · exact ⟨u,v,(ht _ _).mpr ⟨uv.symm,h⟩,um,vm⟩
  obtain ⟨x,y,yx,xm,ym⟩ := pair
  obtain ⟨z,xz,zy⟩ := triangle_at_max ht (fun v => (regular v).trans_le (regular x).symm.le) yx
  let A := (nb R x).erase z
  let B := (nb (rev R) y).erase z
  have ca : A.card=k-1 := by rw [card_erase_of_mem ((mem_nb R _ _).mpr xz)]; exact congrArg (·-1) (regular x)
  have cb : B.card=k-1 := by rw [card_erase_of_mem ((mem_nb (rev R) _ _).mpr zy),regin]
  have ma : m ∈ A := mem_erase.mpr ⟨fun e => ((ht _ _).mp ym).2 (e.symm ▸ zy),(mem_nb R _ _).mpr xm⟩
  have mb : m ∉ B := fun h => ((ht _ _).mp ym).2 ((right yx m h).1)
  obtain ⟨L,sl,cl⟩ := le_card_iff_exists_subset_card.mp
    (show a-1≤(A.erase m).card by rw [card_erase_of_mem ma,ca]; dsimp [k]; omega)
  have count := le_card_sdiff L B
  rw [cl,cb] at count
  obtain ⟨I,si,ci⟩ := le_card_iff_exists_subset_card.mp (show b≤(B \ L).card by dsimp [k] at *; omega)
  have ml : m∉L := fun h => (mem_erase.mp (sl h)).1 rfl
  refine ⟨x,z,y,((ht _ _).mp yx).1.symm,xz,zy,insert m L,I,?_,ci,?_,?_,?_⟩
  · rw [card_insert_of_not_mem ml,cl]; omega
  · apply disjoint_left.mpr
    intro t tl ti
    rcases mem_insert.mp tl with rfl | h
    · exact mb (mem_sdiff.mp (si ti)).1
    · exact (mem_sdiff.mp (si ti)).2 h
  · intro t h
    rcases mem_insert.mp h with rfl | h
    · exact left yx _ ma
    · exact left yx _ (mem_erase.mp (sl h)).2
  · exact fun t h => right yx t (mem_sdiff.mp (si h)).1

/-- Both private leaf sets are nonempty. The exact tree has a+b+3 vertices. -/
theorem positive_sides (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    Universal (Arc a b) (2*(a+b)+1) := by
  rcases lt_trichotomy a b with h | rfl | h
  · apply Pivot.of_exact
    intro R ht
    exact labelled R ht (swap (strict_sides (tournament_reverse ht) ha h (by simp; omega)))
  · intro V _ R ht room
    exact equal_sides a ha R ht (by omega)
  · apply Pivot.of_exact
    intro R ht
    exact labelled R ht (strict_sides ht hb h (Fintype.card_fin _))

theorem at_two_n_minus_five (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    Universal (Arc a b) (2*Fintype.card (Nodes a b)-5) := by
  rw [order,show 2*(a+b+3)-5=2*(a+b)+1 by omega]
  exact positive_sides a b ha hb

theorem near_equal (t : ℕ) (ht : 0<t) : Universal (Arc (t+1) t) (4*t+3) := by
  rw [show 4*t+3 = 2*((t+1)+t)+1 by omega]
  exact positive_sides (t+1) t (by omega) ht

end SumnerLocal.ThreeArmBounds.SubdividedStar
