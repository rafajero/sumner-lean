import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-! A four-vertex spine with arbitrarily oriented leaves at the hub.
The score argument follows community note 1065024. All subsequent constructions
and the score argument itself are proved here. -/

namespace SumnerLocal.MixedBrooms
open Finset
open scoped BigOperators
variable {V : Type} [Fintype V]

def Tournament (R : V → V → Prop) := ∀ a b, R a b ↔ a ≠ b ∧ ¬ R b a

private theorem rev {R : V → V → Prop} (ht : Tournament R) :
    Tournament (fun i j => R j i) := by
  intro i j
  simpa only [ne_comm] using ht j i

private noncomputable def neighbours (R : V → V → Prop) (x : V) : Finset V := by
  classical exact univ.filter (R x)

private theorem mem_nb {R : V → V → Prop} {x y : V} : y ∈ neighbours R x ↔ R x y := by
  classical simp [neighbours]

/-- A subtournament whose vertices have ambient outdegree less than t
contains at most 2t-1 vertices (zero if t=0). -/
theorem low_bound (R : V → V → Prop) (ht : Tournament R) (S : Finset V) (t : ℕ)
    (low : ∀ i ∈ S, (neighbours R i).card < t) : S.card ≤ 2*t-1 := by
  classical
  by_cases empty : S = ∅
  · simp [empty]
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  obtain ⟨i,hi⟩ := card_pos.mp pos
  have tp : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) (low i hi)
  let w (i j : V) := if R i j then 1 else 0
  have pair (i j : V) : w i j + w j i = if j ≠ i then 1 else 0 := by
    by_cases e : j = i
    · subst j
      have hn : ¬ R i i := fun h => ((ht i i).mp h).1 rfl
      simp [w,hn]
    · by_cases h : R i j
      · simp [w,h,((ht i j).mp h).2,e]
      · simp [w,h,(ht j i).mpr ⟨e,h⟩,e]
  have row (i : V) (hi : i ∈ S) : (∑ j ∈ S, w i j) ≤ t - 1 := by
    have sub : S.filter (R i) ⊆ neighbours R i := fun _ h => mem_nb.mpr (mem_filter.mp h).2
    have le := card_le_card sub
    have lt := low i hi
    simp only [w, sum_boole, Nat.cast_id]
    exact Nat.le_trans le (by omega)
  have bound := sum_le_sum row
  have count : 2 * (∑ i ∈ S, ∑ j ∈ S, w i j) = S.card*(S.card-1) := by
    rw [two_mul]
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib, pair, sum_boole]
    calc
      _ = ∑ _i ∈ S, (S.card - 1) := by
        apply sum_congr rfl
        intro i hi
        rw [filter_ne',card_erase_of_mem hi]
        simp
      _ = _ := by simp
  simp only [sum_const, Nat.nsmul_eq_mul] at bound
  have mul : S.card*(S.card-1) ≤ S.card*(2*(t-1)) := by
    rw [← count]
    calc
      _ ≤ 2*(S.card*(t-1)) := Nat.mul_le_mul_left _ bound
      _ = _ := by ac_rfl
  have := Nat.le_of_mul_le_mul_left mul pos
  omega

/-- Degree selection with the endpoint cases included. -/
theorem score (R : V → V → Prop) (ht : Tournament R) (a b : ℕ)
    (size : 2*a-1 + (2*b-1) < Fintype.card V) :
    ∃ h, a ≤ (neighbours (fun i j => R j i) h).card ∧ b ≤ (neighbours R h).card := by
  classical
  let A := univ.filter (fun i => (neighbours (fun i j => R j i) i).card < a)
  let B := univ.filter (fun i => (neighbours R i).card < b)
  have ca := low_bound _ (rev ht) A a (fun _ h => (mem_filter.mp h).2)
  have cb := low_bound _ ht B b (fun _ h => (mem_filter.mp h).2)
  by_contra! fail
  have cover : univ ⊆ A ∪ B := by
    intro i _
    by_cases lt : (neighbours (fun i j => R j i) i).card < a
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,lt⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fail i (Nat.le_of_not_lt lt)⟩)
  have c := card_le_card cover
  have u := card_union_le A B
  rw [card_univ] at c
  omega

private theorem erase_lb (S : Finset V) (v : V) [DecidableEq V] :
    S.card ≤ (S.erase v).card + 1 := by
  rw [card_erase_eq_ite]
  split <;> omega

private theorem tail_pair {R : V → V → Prop} (ht : Tournament R)
    (c p g z : V) (cp : R c p) (pg : R p g) (cg : c ≠ g) (gz : g ≠ z)
    [DecidableEq V] (room : 1 < (((neighbours R c).erase p).erase g).card) :
    ∃ c p g x y : V, [c,p,g,x,y].Nodup ∧ g ≠ z ∧ R c p ∧ R p g ∧ R c x ∧ R c y := by
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp room
  obtain ⟨xg,hx⟩ := mem_erase.mp hx
  obtain ⟨xp,hx⟩ := mem_erase.mp hx
  obtain ⟨yg,hy⟩ := mem_erase.mp hy
  obtain ⟨yp,hy⟩ := mem_erase.mp hy
  have cx := mem_nb.mp hx
  have cy := mem_nb.mp hy
  have cpx := ((ht c p).mp cp).1
  have pgx := ((ht p g).mp pg).1
  have cxx := ((ht c x).mp cx).1
  have cyx := ((ht c y).mp cy).1
  refine ⟨c,p,g,x,y,?_,gz,cp,pg,cx,cy⟩
  simp [List.nodup_cons, *, Ne.symm xg, Ne.symm xp, Ne.symm yg, Ne.symm yp]

/-- In a six-vertex tournament the terminal vertex g of this branch can
avoid any one specified vertex z. -/
theorem marked_six (R : V → V → Prop) (ht : Tournament R) (six : Fintype.card V = 6) (z : V) :
    ∃ c p g x y : V, [c,p,g,x,y].Nodup ∧ g ≠ z ∧ R c p ∧ R p g ∧ R c x ∧ R c y := by
  classical
  by_cases big : ∃ c, 4 ≤ (neighbours R c).card
  · obtain ⟨c,hc⟩ := big
    let O := neighbours R c
    have ez := erase_lb O z
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < (O.erase z).card by change 4 ≤ O.card at hc; omega)
    have aux (p g : V) (hp : p ∈ O.erase z) (hg : g ∈ O.erase z) (pg : R p g) := by
      have cg := mem_nb.mp (mem_erase.mp hg).2
      have ep := erase_lb O p
      have eg := erase_lb (O.erase p) g
      exact tail_pair ht c p g z (mem_nb.mp (mem_erase.mp hp).2) pg ((ht c g).mp cg).1
        (mem_erase.mp hg).1 (by change 1 < ((O.erase p).erase g).card; change 4 ≤ O.card at hc; omega)
    by_cases e : R u v
    · exact aux u v hu hv e
    · exact aux v u hv hu ((ht v u).mpr ⟨uv.symm,e⟩)
  · push_neg at big
    obtain ⟨c,_,hc⟩ := score R ht 0 3 (by omega)
    let O := neighbours R c
    have oc : O.card = 3 := by have := big c; change 3 ≤ O.card at hc; change O.card < 4 at this; omega
    have hcc : c ∉ O := fun h => ((ht c c).mp (mem_nb.mp h)).1 rfl
    let I := (insert c O)ᶜ
    have ic : I.card = 2 := by rw [show I = (insert c O)ᶜ from rfl, card_compl, card_insert_of_not_mem hcc,oc,six]
    have ez := erase_lb I z
    obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (I.erase z).card by omega)
    obtain ⟨gz,gi⟩ := mem_erase.mp hg
    have ng : g ∉ insert c O := mem_compl.mp gi
    have gc : g ≠ c := fun e => ng (mem_insert.mpr (Or.inl e))
    have go : g ∉ O := fun h => ng (mem_insert.mpr (Or.inr h))
    have existsP : ∃ p ∈ O, R p g := by
      by_contra! noP
      have sub : insert c O ⊆ neighbours R g := by
        intro t ht'
        apply mem_nb.mpr
        rcases mem_insert.mp ht' with h | h
        · subst t
          exact (ht g c).mpr ⟨gc,fun e => go (mem_nb.mpr e)⟩
        · exact (ht g t).mpr ⟨fun e => go (e.symm ▸ h),noP t h⟩
      have le := card_le_card sub
      rw [card_insert_of_not_mem hcc,oc] at le
      have := big g
      omega
    obtain ⟨p,hp,pg⟩ := existsP
    have nge : g ∉ O.erase p := fun h => go (mem_erase.mp h).2
    apply tail_pair ht c p g z (mem_nb.mp hp) pg gc.symm gz
    change 1 < ((O.erase p).erase g).card
    rw [erase_eq_of_not_mem nge,card_erase_of_mem hp,oc]
    decide

/-- The six named vertices are the hub h and the branch c,p,g,x,y.
The sets I and O are disjoint leaf sets, also disjoint from all six named
vertices. A copy requires only the indicated arcs, as usual for tree embeddings. -/
def Contains (R : V → V → Prop) (r s : ℕ) : Prop :=
  ∃ (h : V) (I O : Finset V), I.card = r ∧ O.card = s ∧ Disjoint I O ∧
    h ∉ I ∧ h ∉ O ∧ (∀ i ∈ I, R i h) ∧ (∀ j ∈ O, R h j) ∧
    ∃ c p g x y : V, [c,p,g,x,y].Nodup ∧
      (∀ a ∈ [c,p,g,x,y], a ≠ h ∧ a ∉ I ∧ a ∉ O) ∧
      R h g ∧ R c p ∧ R p g ∧ R c x ∧ R c y

private theorem assemble (R : V → V → Prop) (ht : Tournament R) (r s : ℕ)
    (extra : r+s+7 ≤ Fintype.card V)
    (degrees : 2*r-1 + (2*(s+5)-1) < Fintype.card V) : Contains R r s := by
  classical
  obtain ⟨h,hi,ho⟩ := score R ht r (s+5) degrees
  obtain ⟨I,hI,ci⟩ := le_card_iff_exists_subset_card.mp hi
  obtain ⟨A,hA,ca⟩ := le_card_iff_exists_subset_card.mp ho
  obtain ⟨O,hO,co⟩ := le_card_iff_exists_subset_card.mp (show s ≤ A.card by omega)
  have incoming : ∀ i ∈ I, R i h := fun _ e => (mem_nb (R := fun i j => R j i)).mp (hI e)
  have outgoing : ∀ a ∈ A, R h a := fun a e => mem_nb.mp (hA e)
  have hh : ¬ R h h := fun e => ((ht h h).mp e).1 rfl
  have ih : h ∉ I := fun e => hh (incoming h e)
  have ah : h ∉ A := fun e => hh (outgoing h e)
  have apart (a : V) (m : a ∈ A) : a ∉ I :=
    fun n => ((ht h a).mp (outgoing a m)).2 (incoming a n)
  refine ⟨h,I,O,ci,co,disjoint_left.mpr (fun _ a b => apart _ (hO b) a),
    ih,(fun e => ah (hO e)),incoming,(fun a e => outgoing a (hO e)),?_⟩
  let B := A \ O
  have cb : B.card = 5 := by change (A \ O).card = 5; rw [card_sdiff hO,ca,co]; omega
  let W := insert h (I ∪ A)
  have small : W.card < Fintype.card V := by
    have u := card_union_le I A
    have t := card_insert_le h (I ∪ A)
    change (insert h (I ∪ A)).card < Fintype.card V
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Wᶜ.card by rw [card_compl]; omega)
  have zw : z ∉ W := mem_compl.mp hz
  have zh : z ≠ h := fun e => zw (mem_insert.mpr (Or.inl e))
  have zi : z ∉ I := fun e => zw (mem_insert.mpr (Or.inr (mem_union_left _ e)))
  have za : z ∉ A := fun e => zw (mem_insert.mpr (Or.inr (mem_union_right _ e)))
  have zb : z ∉ B := fun e => za (mem_sdiff.mp e).1
  let S := insert z B
  let U := {v : V // v ∈ S}
  have six : Fintype.card U = 6 := by
    change Fintype.card {v : V // v ∈ S} = 6
    rw [Fintype.card_coe,show S = insert z B from rfl,card_insert_of_not_mem zb,cb]
  let rel (u v : U) := R u.val v.val
  have tour : Tournament rel := by
    intro a b
    change R a.val b.val ↔ a ≠ b ∧ ¬ R b.val a.val
    rw [ht]
    exact and_congr_left (fun _ => not_congr Subtype.ext_iff.symm)
  let z' : U := ⟨z,mem_insert_self _ _⟩
  obtain ⟨c,p,g,x,y,nd,gz,cp,pg,cx,cy⟩ := marked_six rel tour six z'
  have rest (v : U) : v.val ≠ h ∧ v.val ∉ I ∧ v.val ∉ O := by
    rcases mem_insert.mp v.property with e | e
    · rw [e]
      exact ⟨zh,zi,fun m => za (hO m)⟩
    · obtain ⟨a,o⟩ := mem_sdiff.mp e
      exact ⟨fun eq => ah (eq ▸ a),apart _ a,o⟩
  have gIn : g.val ∈ B := (mem_insert.mp g.property).resolve_left (fun e => gz (Subtype.ext e))
  refine ⟨c.val,p.val,g.val,x.val,y.val,?_,?_,outgoing _ (mem_sdiff.mp gIn).1,cp,pg,cx,cy⟩
  · exact List.Nodup.map Subtype.val_injective nd
  · intro a ma
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ma
    rcases ma with e | e | e | e | e
    · exact e ▸ rest c
    · exact e ▸ rest p
    · exact e ▸ rest g
    · exact e ▸ rest x
    · exact e ▸ rest y

/-- Sumner's bound 2n-2 for the entire mixed-leaf family, n = r+s+6. -/
theorem sumner_mixed_brooms (R : V → V → Prop) (ht : Tournament R) (r s : ℕ)
    (size : 2*(r+s+6)-2 ≤ Fintype.card V) : Contains R r s :=
  assemble R ht r s (by omega) (by omega)

/-- With at least one incoming leaf, 2n-3 vertices suffice. -/
theorem sumner_mixed_brooms_incoming (R : V → V → Prop) (ht : Tournament R) (r s : ℕ)
    (incoming : 0 < r) (size : 2*(r+s+6)-3 ≤ Fintype.card V) : Contains R r s :=
  assemble R ht r s (by omega) (by omega)

end SumnerLocal.MixedBrooms
