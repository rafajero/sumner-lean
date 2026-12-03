import Sumner_MixedBrooms

/-! Marked embeddings of p→c, p→g, x→c and k outward leaves at c. -/
namespace SumnerLocal.MixedBrooms.OneInward
open Finset
variable {V : Type} [Fintype V]

def At (R : V → V → Prop) (k : ℕ) (D : V → Prop) (g : V) : Prop :=
  ∃ p c x : V, [p,c,x,g].Nodup ∧ R p c ∧ R p g ∧ R x c ∧
    D p ∧ D c ∧ D x ∧ D g ∧ ∃ L : Finset V, L.card = k ∧
    ∀ z ∈ L, D z ∧ z ≠ p ∧ z ≠ c ∧ z ≠ x ∧ z ≠ g ∧ R c z

private def Rich (R : V → V → Prop) (k : ℕ) (S : Finset V) (u : V) : Prop :=
  ∃ L : Finset V, L.card = k ∧ ∀ z ∈ L, z ∈ S ∧ R u z

private theorem dir {R : V → V → Prop} (ht : Tournament R) {i j : V} (ne : i ≠ j) :
    R i j ∨ R j i := by
  by_cases h : R i j
  · exact Or.inl h
  · exact Or.inr ((ht j i).mpr ⟨ne.symm,h⟩)

-- The degree selection on a subtype is the one used in round 11.
private theorem one_rich (R : V → V → Prop) (ht : Tournament R) (S : Finset V)
    (t : ℕ) (nonempty : 0 < S.card) (room : 2*t ≤ S.card) : ∃ u ∈ S, Rich R t S u := by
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

private theorem rich_mono {R : V → V → Prop} {k : ℕ} {S T : Finset V} {u : V}
    (sub : S ⊆ T) : Rich R k S u → Rich R k T u := by
  rintro ⟨L,cl,h⟩
  exact ⟨L,cl,fun z hz => ⟨sub (h z hz).1,(h z hz).2⟩⟩

private theorem get_three (R : V → V → Prop) (ht : Tournament R) (k : ℕ)
    (S : Finset V) (three : 3 ≤ S.card) (room : 2*k+2 ≤ S.card) :
    ∃ i j l : V, i ∈ S ∧ j ∈ S ∧ l ∈ S ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      Rich R k S i ∧ Rich R k S j ∧ Rich R k S l := by
  classical
  obtain ⟨i,hi,ri⟩ := one_rich R ht S k (by omega) (by omega)
  obtain ⟨j,hj,rj⟩ := one_rich R ht (S.erase i) k (by rw [card_erase_of_mem hi]; omega) (by rw [card_erase_of_mem hi]; omega)
  obtain ⟨l,hl,rl⟩ := one_rich R ht ((S.erase i).erase j) k
    (by rw [card_erase_of_mem hj,card_erase_of_mem hi]; omega)
    (by rw [card_erase_of_mem hj,card_erase_of_mem hi]; omega)
  obtain ⟨lj,hl'⟩ := mem_erase.mp hl
  obtain ⟨li,ls⟩ := mem_erase.mp hl'
  obtain ⟨ji,js⟩ := mem_erase.mp hj
  exact ⟨i,j,l,hi,js,ls,ji.symm,li.symm,lj.symm,ri,
    rich_mono (erase_subset _ _) rj,rich_mono (Subset.trans (erase_subset _ _) (erase_subset _ _)) rl⟩

private theorem finish {R : V → V → Prop} (ht : Tournament R) {D : V → Prop} {k : ℕ}
    {C : Finset V} {p c x g : V} (dp : D p) (dc : D c) (dx : D x) (dg : D g)
    (pc : R p c) (pg : R p g) (xc : R x c) (px : p ≠ x) (cg : c ≠ g) (xg : x ≠ g)
    (ok : ∀ z ∈ C, D z) (outside : g ∉ C) (rich : Rich R k C c) : At R k D g := by
  have ne₁ := ((ht p c).mp pc).1
  have ne₂ := ((ht p g).mp pg).1
  have ne₃ := ((ht x c).mp xc).1.symm
  obtain ⟨L,cl,h⟩ := rich
  refine ⟨p,c,x,by simp [List.nodup_cons, *],pc,pg,xc,dp,dc,dx,dg,L,cl,?_⟩
  intro z hz
  obtain ⟨zs,cz⟩ := h z hz
  refine ⟨ok z zs,?_,((ht c z).mp cz).1.symm,?_,fun e => outside (e ▸ zs),cz⟩
  · intro e; subst z; exact ((ht p c).mp pc).2 cz
  · intro e; subst z; exact ((ht x c).mp xc).2 cz

/-- Two prescribed positions and max(3, 2k+2) other available vertices suffice. -/
theorem marked_pair (R : V → V → Prop) (ht : Tournament R) (k : ℕ)
    (D : V → Prop) (S : Finset V) (a b : V) (ab : R a b) (da : D a) (db : D b)
    (as' : a ∉ S) (bs : b ∉ S) (ok : ∀ z ∈ S, D z) (room : max 3 (2*k+2) ≤ S.card) :
    At R k D a ∨ At R k D b := by
  classical
  obtain ⟨three,capacity⟩ := max_le_iff.mp room
  let Good (u : V) := u ∈ S ∧ Rich R k S u
  have na {v : V} (hv : v ∈ S) : v ≠ a := fun e => as' (e ▸ hv)
  have nb {v : V} (hv : v ∈ S) : v ≠ b := fun e => bs (e ▸ hv)
  have first {c x : V} (hc : Good c) (xs : x ∈ S) (xc : R x c) (ac : R a c) :
      At R k D a ∨ At R k D b := Or.inr
    (finish ht da (ok _ hc.1) (ok _ xs) db ac ab xc (na xs).symm (nb hc.1) (nb xs) ok bs hc.2)
  have second {p c x : V} (ps : p ∈ S) (hc : Good c) (dx : D x) (px : p ≠ x)
      (xa : x ≠ a) (pc : R p c) (pa : R p a) (xc : R x c) :
      At R k D a ∨ At R k D b := Or.inl
    (finish ht (ok _ ps) (ok _ hc.1) dx da pc pa xc px (na hc.1) xa ok as' hc.2)
  have path (u v w : V) (hu : Good u) (hv : Good v) (hw : Good w)
      (uv : R u v) (vw : R v w) (uw : u ≠ w) : At R k D a ∨ At R k D b := by
    rcases dir ht (na hv.1).symm with av | va
    · exact first hv hu.1 uv av
    rcases dir ht uw with edge | wu
    · exact second hv.1 hw (ok _ hu.1) ((ht u v).mp uv).1.symm (na hu.1) vw va edge
    rcases dir ht (na hu.1).symm with au | ua
    · exact first hu hw.1 wu au
    rcases dir ht (na hw.1).symm with aw | wa
    · exact first hw hv.1 vw aw
    -- The three rich vertices form a cycle and all beat a. Find a fourth
    -- candidate away from both the cycle and a; b may itself be the candidate.
    let Q := (((insert b S).erase u).erase v).erase w
    have uq : u ∈ insert b S := mem_insert_of_mem hu.1
    have vq : v ∈ (insert b S).erase u := mem_erase.mpr
      ⟨((ht u v).mp uv).1.symm,mem_insert_of_mem hv.1⟩
    have wq : w ∈ ((insert b S).erase u).erase v := mem_erase.mpr
      ⟨((ht v w).mp vw).1.symm,mem_erase.mpr ⟨uw.symm,mem_insert_of_mem hw.1⟩⟩
    have qr : max 1 (2*k) ≤ Q.card := by
      simp only [Q,card_erase_of_mem wq,card_erase_of_mem vq,card_erase_of_mem uq,
        card_insert_of_not_mem bs]
      omega
    have props {z : V} (hz : z ∈ Q) : z ≠ w ∧ z ≠ v ∧ z ≠ u ∧ (z = b ∨ z ∈ S) := by
      simpa only [Q,mem_erase,mem_insert] using hz
    have qok (z : V) (hz : z ∈ Q) : D z := by
      rcases (props hz).2.2.2 with e | e
      · exact e ▸ db
      · exact ok _ e
    have aq : a ∉ Q := by
      intro e; exact ((props e).2.2.2.elim ((ht a b).mp ab).1 as')
    obtain ⟨z,zh,rz⟩ := one_rich R ht Q k (by omega) (by omega)
    obtain ⟨zw,zv,zu,_⟩ := props zh
    have za : z ≠ a := fun e => aq (e ▸ zh)
    rcases dir ht zu with zu' | uz
    · exact second hw.1 hu (qok _ zh) zw.symm za wu wa zu'
    rcases dir ht zv with zv' | vz
    · exact second hu.1 hv (qok _ zh) zu.symm za uv ua zv'
    exact Or.inl (finish ht (ok _ hu.1) (qok _ zh) (ok _ hv.1) da uz ua vz
      ((ht u v).mp uv).1 za (na hv.1) qok aq rz)
  obtain ⟨i,j,l,hi,hj,hl,ij,il,jl,ri,rj,rl⟩ := get_three R ht k S three capacity
  have gi : Good i := ⟨hi,ri⟩
  have gj : Good j := ⟨hj,rj⟩
  have gl : Good l := ⟨hl,rl⟩
  rcases dir ht ij with e | e
  · rcases dir ht jl with f | f
    · exact path i j l gi gj gl e f il
    · rcases dir ht il with g | g
      · exact path i l j gi gl gj g f ij
      · exact path l i j gl gi gj g e jl.symm
  · rcases dir ht il with f | f
    · exact path j i l gj gi gl e f jl
    · rcases dir ht jl with g | g
      · exact path j l i gj gl gi g f ij.symm
      · exact path l j i gl gj gi g e il.symm

/-- At most one vertex of the host can fail to be an endpoint. -/
theorem all_but_one (R : V → V → Prop) (ht : Tournament R) (t : ℕ)
    (size : max 5 (2*t+4) ≤ Fintype.card V) (a b : V) (ne : a ≠ b) :
    At R t (fun _ => True) a ∨ At R t (fun _ => True) b := by
  classical
  let S := ({a,b} : Finset V)ᶜ
  have cs : S.card = Fintype.card V - 2 := by rw [show S = ({a,b} : Finset V)ᶜ from rfl,card_compl,card_pair ne]
  have sa : a ∉ S := by simp [S]
  have sb : b ∉ S := by simp [S]
  rcases dir ht ne with ab | ba
  · exact marked_pair R ht t _ S a b ab trivial trivial sa sb (by simp) (by omega)
  · exact (marked_pair R ht t _ S b a ba trivial trivial sb sa (by simp) (by omega)).symm

/-- The two private leaf sets at h and all the branch vertices are disjoint. -/
def ContainsTree (R : V → V → Prop) (t r s : ℕ) : Prop :=
  ∃ (h : V) (I O : Finset V), I.card = r ∧ O.card = s ∧ Disjoint I O ∧
    h ∉ I ∧ h ∉ O ∧ (∀ i ∈ I, R i h) ∧ (∀ o ∈ O, R h o) ∧
    ∃ g, R h g ∧ At R t (fun z => z ≠ h ∧ z ∉ I ∧ z ∉ O) g

theorem from_degrees (R : V → V → Prop) (ht : Tournament R) (t r s : ℕ)
    (space : r+s+max 6 (2*t+5) ≤ Fintype.card V)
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
  have room : max 3 (2*t+2) ≤ S.card := by
    have u := card_union_le I A
    have v := card_insert_le h (I ∪ A)
    change max 3 (2*t+2) ≤ (insert h (I ∪ A))ᶜ.card
    rw [card_compl]
    omega
  have either : At R t D a ∨ At R t D b := by
    rcases dir ht ab with e | e
    · exact marked_pair R ht t D S a b e (db ma) (db mb) (outside ma) (outside mb) inside room
    · exact (marked_pair R ht t D S b a e (db mb) (db ma) (outside mb) (outside ma) inside room).symm
  rcases either with e | e
  · exact ⟨a,outgoing _ (mem_sdiff.mp ma).1,e⟩
  · exact ⟨b,outgoing _ (mem_sdiff.mp mb).1,e⟩

/-- With t outward leaves and one inward leaf at c, n=r+s+t+5 and the first term is n+max(1,t). -/
theorem host_bound (R : V → V → Prop) (ht : Tournament R) (t r s : ℕ)
    (size : max (r+s+max 6 (2*t+5)) (2*(r+s)+4) ≤ Fintype.card V) : ContainsTree R t r s :=
  from_degrees R ht t r s (by omega) (by omega)

theorem incoming_bound (R : V → V → Prop) (ht : Tournament R) (t r s : ℕ)
    (inward : 0 < r)
    (size : max (r+s+max 6 (2*t+5)) (2*(r+s)+3) ≤ Fintype.card V) : ContainsTree R t r s :=
  from_degrees R ht t r s (by omega) (by omega)

/-- At one leaf in each direction at c and four incoming leaves at h, eleven vertices suffice. -/
theorem ten_in_eleven (R : V → V → Prop) (ht : Tournament R)
    (size : 11 ≤ Fintype.card V) : ContainsTree R 1 4 0 :=
  incoming_bound R ht 1 4 0 (by decide) (by simpa using size)

end SumnerLocal.MixedBrooms.OneInward
