import Sumner_MixedBrooms

/-! The spine c ← p → g ← h, with an arbitrary outward star at c.
An endpoint can be forced into any pair in a tournament of order 2t+3. -/
namespace SumnerLocal.MixedBrooms.ReversedSpine
open Finset
variable {V : Type} [Fintype V]

/-- The branch is inside D, ends at g, and has t distinct leaves at c. -/
def At (R : V → V → Prop) (t : ℕ) (D : V → Prop) (g : V) : Prop :=
  D g ∧ ∃ p c : V, D p ∧ D c ∧ [p,c,g].Nodup ∧ R p c ∧ R p g ∧
    ∃ L : Finset V, L.card = t ∧
      ∀ z ∈ L, D z ∧ z ≠ p ∧ z ≠ c ∧ z ≠ g ∧ R c z

private def Rich (R : V → V → Prop) (t : ℕ) (S : Finset V) (u : V) : Prop :=
  ∃ L : Finset V, L.card = t ∧ ∀ z ∈ L, z ∈ S ∧ R u z

private theorem direction {R : V → V → Prop} (ht : Tournament R) {a b : V}
    (ne : a ≠ b) : R a b ∨ R b a := by
  by_cases e : R a b
  · exact Or.inl e
  · exact Or.inr ((ht b a).mpr ⟨ne.symm,e⟩)

private theorem one_rich (R : V → V → Prop) (ht : Tournament R) (S : Finset V)
    (t : ℕ) (pos : 0 < t) (room : 2*t ≤ S.card) : ∃ u ∈ S, Rich R t S u := by
  classical
  let U := {v : V // v ∈ S}
  let rel (i j : U) := R i.val j.val
  have tour : Tournament rel := by
    intro i j
    change R i.val j.val ↔ i ≠ j ∧ ¬ R j.val i.val
    rw [ht]
    exact and_congr_left (fun _ => not_congr Subtype.ext_iff.symm)
  have cu : Fintype.card U = S.card := Fintype.card_coe _
  obtain ⟨u,_,deg⟩ := score rel tour 0 t (by omega)
  obtain ⟨K,hK,ck⟩ := le_card_iff_exists_subset_card.mp deg
  let incl : U ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨u.val,u.property,K.map incl,by simpa using ck,?_⟩
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
  exact ⟨v.property,(mem_filter.mp (hK hv)).2⟩

private theorem two_rich (R : V → V → Prop) (ht : Tournament R) (S : Finset V)
    (t : ℕ) (pos : 0 < t) (room : 2*t+1 ≤ S.card) :
    ∃ u ∈ S, ∃ v ∈ S, R u v ∧ Rich R t S u ∧ Rich R t S v := by
  classical
  obtain ⟨u,hu,ru⟩ := one_rich R ht S t pos (by omega)
  obtain ⟨v,hv,rv⟩ := one_rich R ht (S.erase u) t pos (by rw [card_erase_of_mem hu]; omega)
  obtain ⟨vu,vs⟩ := mem_erase.mp hv
  obtain ⟨L,cl,hL⟩ := rv
  have rich : Rich R t S v :=
    ⟨L,cl,fun z hz => ⟨(mem_erase.mp (hL z hz).1).2,(hL z hz).2⟩⟩
  rcases direction ht vu with e | e
  · exact ⟨v,vs,u,hu,e,rich,ru⟩
  · exact ⟨u,hu,v,vs,e,ru,rich⟩

private theorem finish {R : V → V → Prop} (ht : Tournament R) {D : V → Prop}
    {S : Finset V} {g p c : V} {t : ℕ} (inD : ∀ z ∈ S, D z)
    (dg : D g) (dp : D p) (dc : c ∈ S) (outside : g ∉ S)
    (pc : R p c) (pg : R p g) (rich : Rich R t S c) : At R t D g := by
  have n1 := ((ht p c).mp pc).1
  have n2 := ((ht p g).mp pg).1
  have n3 : c ≠ g := fun e => outside (e ▸ dc)
  obtain ⟨L,cl,supply⟩ := rich
  refine ⟨dg,p,c,dp,inD c dc,by simp [List.nodup_cons, *],pc,pg,L,cl,?_⟩
  intro z hz
  obtain ⟨zs,cz⟩ := supply z hz
  refine ⟨inD z zs,?_,((ht c z).mp cz).1.symm,fun e => outside (e ▸ zs),cz⟩
  intro eq
  subst z
  exact ((ht p c).mp pc).2 cz

/-- Given an ordered marked pair a→b and at least 2t+1 additional vertices
in D, either a or b can receive g. -/
theorem marked_pair (R : V → V → Prop) (ht : Tournament R) (t : ℕ) (pos : 0 < t)
    (D : V → Prop) (S : Finset V) (a b : V) (ab : R a b) (da : D a) (db : D b)
    (as' : a ∉ S) (bs : b ∉ S) (inD : ∀ z ∈ S, D z) (room : 2*t+1 ≤ S.card) :
    At R t D a ∨ At R t D b := by
  obtain ⟨u,hu,v,hv,uv,ru,rv⟩ := two_rich R ht S t pos room
  rcases direction ht (show a ≠ u from fun e => as' (e.symm ▸ hu)) with au | ua
  · exact Or.inr (finish ht inD db da hu bs au ab ru)
  · exact Or.inl (finish ht inD da (inD u hu) hv as' uv ua rv)

/-- At most one vertex of the host can fail to be an endpoint. -/
theorem all_but_one (R : V → V → Prop) (ht : Tournament R) (t : ℕ) (pos : 0 < t)
    (size : 2*t+3 ≤ Fintype.card V) (a b : V) (ne : a ≠ b) :
    At R t (fun _ => True) a ∨ At R t (fun _ => True) b := by
  classical
  let S := ({a,b} : Finset V)ᶜ
  have cs : S.card = Fintype.card V - 2 := by rw [show S = ({a,b} : Finset V)ᶜ from rfl,card_compl,card_pair ne]
  have sa : a ∉ S := by simp [S]
  have sb : b ∉ S := by simp [S]
  rcases direction ht ne with ab | ba
  · exact marked_pair R ht t pos _ S a b ab trivial trivial sa sb (by simp) (by omega)
  · exact (marked_pair R ht t pos _ S b a ba trivial trivial sb sa (by simp) (by omega)).symm

/-- The two private leaf sets at h and all the branch vertices are disjoint. -/
def ContainsTree (R : V → V → Prop) (t r s : ℕ) : Prop :=
  ∃ (h : V) (I O : Finset V), I.card = r ∧ O.card = s ∧ Disjoint I O ∧
    h ∉ I ∧ h ∉ O ∧ (∀ i ∈ I, R i h) ∧ (∀ o ∈ O, R h o) ∧
    ∃ g, R h g ∧ At R t (fun z => z ≠ h ∧ z ∉ I ∧ z ∉ O) g

theorem from_degrees (R : V → V → Prop) (ht : Tournament R) (t r s : ℕ)
    (pos : 0 < t) (space : r+s+2*t+4 ≤ Fintype.card V)
    (degrees : 2*r-1 + (2*(s+2)-1) < Fintype.card V) : ContainsTree R t r s := by
  classical
  obtain ⟨h,hi,ho⟩ := score R ht r (s+2) degrees
  obtain ⟨I,hI,ci⟩ := le_card_iff_exists_subset_card.mp hi
  obtain ⟨A,hA,ca⟩ := le_card_iff_exists_subset_card.mp ho
  obtain ⟨O,hO,co⟩ := le_card_iff_exists_subset_card.mp (show s ≤ A.card by omega)
  have incoming (i) (e : i ∈ I) : R i h := (mem_filter.mp (hI e)).2
  have outgoing (a) (e : a ∈ A) : R h a := (mem_filter.mp (hA e)).2
  have hh : ¬ R h h := fun e => ((ht h h).mp e).1 rfl
  have ih : h ∉ I := fun e => hh (incoming h e)
  have ah : h ∉ A := fun e => hh (outgoing h e)
  have apart (a : V) (m : a ∈ A) : a ∉ I :=
    fun n => ((ht h a).mp (outgoing a m)).2 (incoming a n)
  refine ⟨h,I,O,ci,co,disjoint_left.mpr (fun _ a b => apart _ (hO b) a),
    ih,(fun e => ah (hO e)),incoming,(fun a e => outgoing a (hO e)),?_⟩
  let B := A \ O
  have cb : B.card = 2 := by change (A \ O).card = 2; rw [card_sdiff hO,ca,co]; omega
  obtain ⟨a,b,ab,Bab⟩ := card_eq_two.mp cb
  have ma : a ∈ B := by simp [Bab]
  have mb : b ∈ B := by simp [Bab]
  let D (z : V) := z ≠ h ∧ z ∉ I ∧ z ∉ O
  have db {z : V} (m : z ∈ B) : D z := by
    obtain ⟨za,zo⟩ := mem_sdiff.mp m
    exact ⟨fun e => ah (e ▸ za),apart _ za,zo⟩
  let S := (insert h (I ∪ A))ᶜ
  have inside (z : V) (m : z ∈ S) : D z := by
    have ex := mem_compl.mp m
    simp only [mem_insert,mem_union,not_or] at ex
    exact ⟨ex.1,ex.2.1, fun o => ex.2.2 (hO o)⟩
  have outside {z : V} (m : z ∈ B) : z ∉ S := by
    intro f
    exact mem_compl.mp f (mem_insert.mpr (Or.inr (mem_union_right _ (mem_sdiff.mp m).1)))
  have room : 2*t+1 ≤ S.card := by
    have u := card_union_le I A
    have v := card_insert_le h (I ∪ A)
    change 2*t+1 ≤ (insert h (I ∪ A))ᶜ.card
    rw [card_compl]
    omega
  have either : At R t D a ∨ At R t D b := by
    rcases direction ht ab with e | e
    · exact marked_pair R ht t pos D S a b e (db ma) (db mb) (outside ma) (outside mb) inside room
    · exact (marked_pair R ht t pos D S b a e (db mb) (db ma) (outside mb) (outside ma) inside room).symm
  rcases either with e | e
  · exact ⟨a,outgoing _ (mem_sdiff.mp ma).1,e⟩
  · exact ⟨b,outgoing _ (mem_sdiff.mp mb).1,e⟩

/-- With n=r+s+t+4, the first term is n+t. -/
theorem host_bound (R : V → V → Prop) (ht : Tournament R) (t r s : ℕ) (pos : 0 < t)
    (size : max (r+s+2*t+4) (2*(r+s)+4) ≤ Fintype.card V) : ContainsTree R t r s :=
  from_degrees R ht t r s pos (by omega) (by omega)

theorem incoming_bound (R : V → V → Prop) (ht : Tournament R) (t r s : ℕ)
    (pos : 0 < t) (inward : 0 < r)
    (size : max (r+s+2*t+4) (2*(r+s)+3) ≤ Fintype.card V) : ContainsTree R t r s :=
  from_degrees R ht t r s pos (by omega) (by omega)

/-- At t=2,r=4,s=0, the ten-vertex tree embeds in every twelve-vertex host. -/
theorem ten_in_twelve (R : V → V → Prop) (ht : Tournament R)
    (size : 12 ≤ Fintype.card V) : ContainsTree R 2 4 0 :=
  incoming_bound R ht 2 4 0 (by decide) (by decide) (by simpa using size)

end SumnerLocal.MixedBrooms.ReversedSpine
