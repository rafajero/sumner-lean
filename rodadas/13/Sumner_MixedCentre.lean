import Sumner_MixedBrooms

/-! Marked broom with i private predecessors and k private successors at c. -/
namespace SumnerLocal.MixedBrooms.MixedCentre
open Finset
open scoped BigOperators
variable {V : Type} [Fintype V]

def At (R : V → V → Prop) (i k : ℕ) (D : V → Prop) (g : V) : Prop :=
  ∃ (p c : V) (I O : Finset V), D p ∧ D c ∧ D g ∧ c ≠ g ∧ R p c ∧ R p g ∧
    I.card = i ∧ O.card = k ∧
    (∀ z ∈ I, D z ∧ z ≠ p ∧ z ≠ g ∧ R z c) ∧
    (∀ z ∈ O, D z ∧ z ≠ g ∧ R c z)

-- The arcs force p ≠ c, p ≠ g, c outside both sets, p outside O, and I ∩ O empty.
theorem distinct_roles [DecidableEq V] {R : V → V → Prop} (ht : Tournament R) {c p g : V}
    {I O : Finset V} (pc : R p c) (pg : R p g) (cg : c ≠ g)
    (hin : ∀ z ∈ I, z ≠ p ∧ z ≠ g ∧ R z c) (hout : ∀ z ∈ O, z ≠ g ∧ R c z) :
    [p,c,g].Nodup ∧ Disjoint I O ∧ ∀ z ∈ I ∪ O, z ≠ p ∧ z ≠ c ∧ z ≠ g := by
  have np := ((ht p c).mp pc).1
  have ng := ((ht p g).mp pg).1
  refine ⟨by simp [List.nodup_cons, *],disjoint_left.mpr (fun h l r =>
    ((ht _ _).mp (hin h l).2.2).2 (hout h r).2),?_⟩
  intro z hz
  rcases mem_union.mp hz with a | a
  · exact ⟨(hin z a).1,((ht z c).mp (hin z a).2.2).1,(hin z a).2.1⟩
  · exact ⟨fun e => ((ht p c).mp pc).2 (e ▸ (hout z a).2),
      ((ht c z).mp (hout z a).2).1.symm,(hout z a).1⟩

private def opp (R : V → V → Prop) (x y : V) := R y x
private theorem rev {R : V → V → Prop} (ht : Tournament R) : Tournament (opp R) := by
  intro x y; simpa only [opp,ne_comm] using ht y x

private noncomputable def nb (R : V → V → Prop) (S : Finset V) (x : V) : Finset V := by
  classical exact S.filter (R x)
private theorem mem_nb {R : V → V → Prop} {S : Finset V} {x y : V} :
    y ∈ nb R S x ↔ y ∈ S ∧ R x y := by classical simp [nb]
private theorem bigger {R : V → V → Prop} {S T : Finset V} {x : V} (sub : S ⊆ T) :
    nb R S x ⊆ nb R T x := fun _ h => mem_nb.mpr ⟨sub (mem_nb.mp h).1,(mem_nb.mp h).2⟩
private theorem dir {R : V → V → Prop} (ht : Tournament R) {x y : V} (ne : x ≠ y) :
    R x y ∨ R y x := by
  by_cases h : R x y
  · exact Or.inl h
  · exact Or.inr ((ht y x).mpr ⟨ne.symm,h⟩)

private theorem low (R : V → V → Prop) (ht : Tournament R) (S : Finset V) (k : ℕ) :
    (@Finset.filter V (fun c => (nb R S c).card < k) (by classical infer_instance) S).card ≤ 2*k-1 := by
  classical
  let L := S.filter (fun c => (nb R S c).card < k)
  let U := {x : V // x ∈ L}
  let rel (x y : U) := R x.val y.val
  have law : Tournament rel := by
    intro a b; change R a.val b.val ↔ a ≠ b ∧ ¬ R b.val a.val
    rw [ht]; exact and_congr_left (fun _ => not_congr Subtype.ext_iff.symm)
  have bij : Fintype.card U = L.card := Fintype.card_coe _
  by_contra! fail
  change 2*k-1 < L.card at fail
  obtain ⟨c,_,h⟩ := score rel law 0 k (by omega)
  obtain ⟨A,hA,ca⟩ := le_card_iff_exists_subset_card.mp h
  let incl : U ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have sub : A.map incl ⊆ nb R S c.val := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
    exact mem_nb.mpr ⟨(mem_filter.mp v.property).1,(mem_filter.mp (hA hv)).2⟩
  have := card_le_card sub
  rw [card_map,ca] at this
  exact (Nat.not_lt_of_ge this) (mem_filter.mp c.property).2

private theorem pick (R : V → V → Prop) (ht : Tournament R) (S : Finset V) (j : ℕ)
    (size : 2*j-1 < S.card) : ∃ c ∈ S, j ≤ (nb R S c).card := by
  classical
  by_contra! h
  have eq : S.filter (fun c => (nb R S c).card < j) = S := filter_true_of_mem h
  have bound := low R ht S j
  rw [eq] at bound
  omega

private theorem balanced (R : V → V → Prop) (ht : Tournament R) (U : Finset V) (i : ℕ)
    (size : U.card = 2*i+1) (upper : ∀ z ∈ U, (nb R U z).card ≤ i) :
    ∀ z ∈ U, i ≤ (nb R U z).card := by
  classical
  let w (x y : V) := if R x y then 1 else 0
  have pair (x y : V) : w x y + w y x = if y ≠ x then 1 else 0 := by
    by_cases e : y = x
    · subst y; have h : ¬ R x x := fun f => ((ht x x).mp f).1 rfl
      simp [w,h]
    · by_cases h : R x y
      · simp [w,h,((ht x y).mp h).2,e]
      · simp [w,h,(ht y x).mpr ⟨e,h⟩,e]
  have total : 2 * (∑ x ∈ U, (nb R U x).card) = U.card*(U.card-1) := by
    have row (x : V) : (nb R U x).card = ∑ y ∈ U, w x y := by simp [nb,w,sum_boole]
    simp_rw [row]
    rw [two_mul]; conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]; simp_rw [← sum_add_distrib, pair, sum_boole]
    calc
      _ = ∑ _x ∈ U, (U.card - 1) := by
        apply sum_congr rfl; intro x hx; rw [filter_ne',card_erase_of_mem hx]; simp
      _ = _ := by simp
  intro z hz
  by_contra! l
  have strict := sum_lt_sum upper ⟨z,hz,l⟩
  simp only [sum_const,Nat.nsmul_eq_mul] at strict
  rw [size, Nat.add_sub_cancel,show (2*i+1)*(2*i) = 2*((2*i+1)*i) by ac_rfl] at total
  rw [size] at strict
  exact (Nat.ne_of_lt strict) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) total)

private theorem produce {R : V → V → Prop} {i k : ℕ} {D : V → Prop}
    {g p c : V} {A B : Finset V} (dp : D p) (dc : D c) (dg : D g) (cg : c ≠ g)
    (pc : R p c) (pg : R p g) (hin : i ≤ A.card) (hout : k ≤ B.card)
    (ai : ∀ z ∈ A, D z ∧ z ≠ p ∧ z ≠ g ∧ R z c)
    (bo : ∀ z ∈ B, D z ∧ z ≠ g ∧ R c z) : At R i k D g := by
  obtain ⟨I,hI,ci⟩ := le_card_iff_exists_subset_card.mp hin
  obtain ⟨O,hO,co⟩ := le_card_iff_exists_subset_card.mp hout
  exact ⟨p,c,I,O,dp,dc,dg,cg,pc,pg,ci,co,fun z hz => ai z (hI hz),fun z hz => bo z (hO hz)⟩

/-- The two marks are a→b. All other vertices, including the eventual
private leaves, are available inside D. -/
theorem marked_pair (R : V → V → Prop) (ht : Tournament R) (i k : ℕ) (pos : 0 < i)
    (D : V → Prop) (S : Finset V) (a b : V) (ab : R a b) (da : D a) (db : D b)
    (as' : a ∉ S) (bs : b ∉ S) (ok : ∀ z ∈ S, D z)
    (room : 2*i+1+(2*k-1) ≤ S.card) : At R i k D a ∨ At R i k D b := by
  classical
  let Good := S.filter (fun c => k ≤ (nb R S c).card)
  have subGood : Good ⊆ S := filter_subset _ _
  have eqBad : S \ Good = @Finset.filter V (fun c => (nb R S c).card < k)
      (by classical infer_instance) S := by
    ext z; simp [Good]; tauto
  have count := card_sdiff subGood
  rw [eqBad] at count
  have smaller := card_le_card subGood
  have badBound := low R ht S k
  obtain ⟨U,ug,cu⟩ := le_card_iff_exists_subset_card.mp
    (show 2*i+1 ≤ Good.card by omega)
  have us {z : V} (hz : z ∈ U) : z ∈ S := (mem_filter.mp (ug hz)).1
  have rich {z : V} (hz : z ∈ U) : k ≤ (nb R S z).card := (mem_filter.mp (ug hz)).2
  have na {z : V} (hz : z ∈ S) : z ≠ a := fun e => as' (e ▸ hz)
  have nb' {z : V} (hz : z ∈ S) : z ≠ b := fun e => bs (e ▸ hz)
  let N (v : V) := nb (opp R) U v
  let Goal := At R i k D a ∨ At R i k D b
  have first {c : V} (cu' : c ∈ U) (deg : i ≤ (N c).card) (ac : R a c) : Goal := by
    apply Or.inr
    apply produce da (ok _ (us cu')) db (nb' (us cu')) ac ab deg (rich cu')
    · intro z hz
      obtain ⟨zu,edge⟩ := mem_nb.mp hz
      exact ⟨ok _ (us zu),na (us zu),nb' (us zu),edge⟩
    · intro z hz
      obtain ⟨zs,edge⟩ := mem_nb.mp hz
      exact ⟨ok _ zs,nb' zs,edge⟩
  have second {p c : V} (pu : p ∈ U) (dc : D c) (ca : c ≠ a) (pc : R p c) (pa : R p a)
      {I O : Finset V} (hi : i+1 ≤ I.card) (ho : k ≤ O.card)
      (ins : ∀ z ∈ I, D z ∧ z ≠ a ∧ R z c) (outs : ∀ z ∈ O, D z ∧ z ≠ a ∧ R c z) : Goal := by
    apply Or.inl
    have room' : i ≤ (I.erase p).card := by rw [card_erase_eq_ite]; split <;> omega
    apply produce (ok _ (us pu)) dc da ca pc pa room' ho _ outs
    intro z hz
    obtain ⟨zp,zi⟩ := mem_erase.mp hz
    exact ⟨(ins _ zi).1,zp,(ins _ zi).2⟩
  have stdOut {c z : V} (hz : z ∈ nb R S c) : D z ∧ z ≠ a ∧ R c z :=
    ⟨ok _ (mem_nb.mp hz).1,na (mem_nb.mp hz).1,(mem_nb.mp hz).2⟩
  have stdIn {c z : V} (hz : z ∈ N c) : D z ∧ z ≠ a ∧ R z c :=
    ⟨ok _ (us (mem_nb.mp hz).1),na (us (mem_nb.mp hz).1),(mem_nb.mp hz).2⟩
  have route {p c : V} (pu : p ∈ U) (hc : c ∈ U) (pc : R p c)
      (dp : i ≤ (N p).card) (dc : i+1 ≤ (N c).card) : Goal := by
    rcases dir ht (na (us pu)).symm with ap | pa
    · exact first pu dp ap
    · exact second pu (ok _ (us hc)) (na (us hc)) pc pa dc (rich hc)
        (fun _ hz => stdIn hz) (fun _ hz => stdOut hz)
  by_cases high : ∃ c ∈ U, i+1 ≤ (N c).card
  · obtain ⟨c,hc,dc⟩ := high
    obtain ⟨v,hv,dv⟩ := pick (opp R) (rev ht) (U.erase c) i
      (by rw [card_erase_of_mem hc,cu]; omega)
    obtain ⟨vc,vu⟩ := mem_erase.mp hv
    have sub : nb (opp R) (U.erase c) v ⊆ N v := bigger (erase_subset _ _)
    have le := card_le_card sub
    rcases dir ht vc with edge | edge
    · exact route vu hc edge (by omega) dc
    · have extra : c ∈ N v := mem_nb.mpr ⟨hc,edge⟩
      have absent : c ∉ nb (opp R) (U.erase c) v := fun e => not_mem_erase _ _ (mem_nb.mp e).1
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => absent (eq ▸ extra)⟩)
      exact route hc vu edge (by omega) (by omega)
  push_neg at high
  have reg (c) (hz : c ∈ U) : i ≤ (N c).card :=
    balanced (opp R) (rev ht) U i cu (fun v hv => by have := high v hv; change (N v).card ≤ i; omega) c hz
  by_cases reached : ∃ c ∈ U, R a c
  · obtain ⟨c,hc,ac⟩ := reached
    exact first hc (reg _ hc) ac
  push_neg at reached
  have beatsA {c : V} (hc : c ∈ U) : R c a := (ht c a).mpr ⟨na (us hc),reached c hc⟩
  let Q := (insert b S) \ U
  have subU : U ⊆ insert b S := fun _ hz => mem_insert_of_mem (us hz)
  have qsize : 2*k-1 < Q.card := by
    change 2*k-1 < ((insert b S) \ U).card
    rw [card_sdiff subU,card_insert_of_not_mem bs,cu]
    omega
  have qs {z : V} (hz : z ∈ Q) : z = b ∨ z ∈ S := mem_insert.mp (mem_sdiff.mp hz).1
  have qok {z : V} (hz : z ∈ Q) : D z := (qs hz).elim (fun e => e ▸ db) (ok _)
  have qna {z : V} (hz : z ∈ Q) : z ≠ a :=
    (qs hz).elim (fun e => e ▸ ((ht a b).mp ab).1.symm) na
  obtain ⟨z,zq,rz⟩ := pick R ht Q k qsize
  have zu := (mem_sdiff.mp zq).2
  by_cases edge : ∃ c ∈ U, R z c
  · obtain ⟨c,hc,zc⟩ := edge
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (N c).card by have := reg c hc; omega)
    have pu := (mem_nb.mp hp).1
    have za : z ∉ N c := fun e => zu (mem_nb.mp e).1
    apply second pu (ok _ (us hc)) (na (us hc)) (mem_nb.mp hp).2 (beatsA pu)
      (I := insert z (N c)) (by rw [card_insert_of_not_mem za]; have := reg c hc; omega) (rich hc) _ (fun _ h => stdOut h)
    intro v hv
    rcases mem_insert.mp hv with e | e
    · subst v; exact ⟨qok zq,qna zq,zc⟩
    · exact stdIn e
  push_neg at edge
  have beatsZ {c : V} (hc : c ∈ U) : R c z :=
    (ht c z).mpr ⟨fun e => zu (e ▸ hc),edge c hc⟩
  obtain ⟨p,pu⟩ := card_pos.mp (show 0 < U.card by omega)
  exact second pu (qok zq) (qna zq) (beatsZ pu) (beatsA pu) (I := U) (by omega) rz
    (fun _ h => ⟨ok _ (us h),na (us h),beatsZ h⟩)
    (fun _ h => ⟨qok (mem_nb.mp h).1,qna (mem_nb.mp h).1,(mem_nb.mp h).2⟩)

/-- At most one vertex of the host can fail to be an endpoint. -/
theorem all_but_one (R : V → V → Prop) (ht : Tournament R) (i k : ℕ) (pos : 0 < i)
    (size : (2*i+3+(2*k-1)) ≤ Fintype.card V) (a b : V) (ne : a ≠ b) :
    At R i k (fun _ => True) a ∨ At R i k (fun _ => True) b := by
  classical
  let S := ({a,b} : Finset V)ᶜ
  have cs : S.card = Fintype.card V - 2 := by rw [show S = ({a,b} : Finset V)ᶜ from rfl,card_compl,card_pair ne]
  have sa : a ∉ S := by simp [S]
  have sb : b ∉ S := by simp [S]
  rcases dir ht ne with ab | ba
  · exact marked_pair R ht i k pos _ S a b ab trivial trivial sa sb (by simp) (by omega)
  · exact (marked_pair R ht i k pos _ S b a ba trivial trivial sb sa (by simp) (by omega)).symm

/-- The two private leaf sets at h and all the branch vertices are disjoint. -/
def ContainsTree (R : V → V → Prop) (i k r s : ℕ) : Prop :=
  ∃ (h : V) (I O : Finset V), I.card = r ∧ O.card = s ∧ Disjoint I O ∧
    h ∉ I ∧ h ∉ O ∧ (∀ i ∈ I, R i h) ∧ (∀ o ∈ O, R h o) ∧
    ∃ g, R h g ∧ At R i k (fun z => z ≠ h ∧ z ∉ I ∧ z ∉ O) g

theorem from_degrees (R : V → V → Prop) (ht : Tournament R) (i k r s : ℕ) (pos : 0 < i)
    (space : r+s+2*i+4+(2*k-1) ≤ Fintype.card V)
    (degrees : 2*r-1 + (2*(s+2)-1) < Fintype.card V) : ContainsTree R i k r s := by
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
  have room : 2*i+1+(2*k-1) ≤ S.card := by
    have u := card_union_le I A
    have v := card_insert_le h (I ∪ A)
    change 2*i+1+(2*k-1) ≤ (insert h (I ∪ A))ᶜ.card
    rw [card_compl]
    omega
  have either : At R i k D a ∨ At R i k D b := by
    rcases dir ht ab with e | e
    · exact marked_pair R ht i k pos D S a b e (db ma) (db mb) (outside ma) (outside mb) inside room
    · exact (marked_pair R ht i k pos D S b a e (db mb) (db ma) (outside mb) (outside ma) inside room).symm
  rcases either with e | e
  · exact ⟨a,outgoing _ (mem_sdiff.mp ma).1,e⟩
  · exact ⟨b,outgoing _ (mem_sdiff.mp mb).1,e⟩

theorem host_bound (R : V → V → Prop) (ht : Tournament R) (i k r s : ℕ) (pos : 0 < i)
    (size : max (r+s+2*i+4+(2*k-1)) (2*(r+s)+4) ≤ Fintype.card V) : ContainsTree R i k r s :=
  from_degrees R ht i k r s pos (by omega) (by omega)

theorem incoming_bound (R : V → V → Prop) (ht : Tournament R) (i k r s : ℕ)
    (pos : 0 < i) (inc : 0 < r)
    (size : max (r+s+2*i+4+(2*k-1)) (2*(r+s)+3) ≤ Fintype.card V) : ContainsTree R i k r s :=
  from_degrees R ht i k r s pos (by omega) (by omega)

theorem eleven_in_thirteen (R : V → V → Prop) (ht : Tournament R)
    (size : 13 ≤ Fintype.card V) : ContainsTree R 2 1 4 0 :=
  incoming_bound R ht 2 1 4 0 (by decide) (by decide) (by simpa using size)

/-- Insert w between h and g: h→w→g←p→c. Both hubs may have mixed leaves. -/
def ContainsFive (R : V → V → Prop) (i k r s : ℕ) : Prop :=
  ∃ (h w : V) (I O : Finset V), I.card = r ∧ O.card = s ∧ Disjoint I O ∧
    h ∉ I ∧ h ∉ O ∧ w ∉ I ∧ w ∉ O ∧ R h w ∧
    (∀ v ∈ I, R v h) ∧ (∀ v ∈ O, R h v) ∧
    ∃ g, R w g ∧ At R i k (fun z => z ≠ h ∧ z ≠ w ∧ z ∉ I ∧ z ∉ O) g

/-- Four spare successors of h contain a fork w→a,w→b. Reserve just w
and use a,b as the marks: the fourth spare vertex is available to the branch. -/
theorem five_from_degrees (R : V → V → Prop) (ht : Tournament R) (i k r s : ℕ) (pos : 0 < i)
    (space : r+s+2*i+5+(2*k-1) ≤ Fintype.card V)
    (degrees : 2*r-1 + (2*(s+4)-1) < Fintype.card V) : ContainsFive R i k r s := by
  classical
  obtain ⟨h,hi,ho⟩ := score R ht r (s+4) degrees
  obtain ⟨I,hI,ci⟩ := le_card_iff_exists_subset_card.mp hi
  obtain ⟨A,hA,ca⟩ := le_card_iff_exists_subset_card.mp ho
  obtain ⟨O,hO,co⟩ := le_card_iff_exists_subset_card.mp (show s ≤ A.card by omega)
  have inc {v} (hv : v ∈ I) : R v h := (mem_filter.mp (hI hv)).2
  have out {v} (hv : v ∈ A) : R h v := (mem_filter.mp (hA hv)).2
  have apart {v} (hv : v ∈ A) : v ∉ I := fun e => ((ht h v).mp (out hv)).2 (inc e)
  have hh : ¬ R h h := fun e => ((ht h h).mp e).1 rfl
  let B := A \ O
  have cb : B.card = 4 := by change (A \ O).card = 4; rw [card_sdiff hO,ca,co]; omega
  obtain ⟨w,wb,dw⟩ := pick R ht B 2 (by omega)
  obtain ⟨P,hP,cp⟩ := le_card_iff_exists_subset_card.mp dw
  obtain ⟨a,b,anb,eqP⟩ := card_eq_two.mp cp
  have oa : a ∈ nb R B w := hP (by simp [eqP])
  have ob : b ∈ nb R B w := hP (by simp [eqP])
  obtain ⟨wa,wo⟩ := mem_sdiff.mp wb
  refine ⟨h,w,I,O,ci,co,disjoint_left.mpr (fun _ l m => apart (hO m) l),
    fun e => hh (inc e),fun e => hh (out (hO e)),apart wa,wo,out wa,
    fun _ e => inc e,fun _ e => out (hO e),?_⟩
  let D (z : V) := z ≠ h ∧ z ≠ w ∧ z ∉ I ∧ z ∉ O
  have elig {v : V} (hv : v ∈ nb R B w) : D v := by
    obtain ⟨vb,wv⟩ := mem_nb.mp hv
    obtain ⟨va,vo⟩ := mem_sdiff.mp vb
    exact ⟨((ht h v).mp (out va)).1.symm,((ht w v).mp wv).1.symm,apart va,vo⟩
  let E := insert h (insert w (insert a (insert b (I ∪ O))))
  let S := Eᶜ
  have avail {v : V} (e : v ∈ S) : D v := by
    have ex := mem_compl.mp e
    simp only [E,mem_insert,mem_union,not_or] at ex
    exact ⟨ex.1,ex.2.1,ex.2.2.2.2⟩
  have sa : a ∉ S := by simp [S,E]
  have sb : b ∉ S := by simp [S,E]
  have room : 2*i+1+(2*k-1) ≤ S.card := by
    have h1 := card_union_le I O
    have h2 := card_insert_le b (I ∪ O)
    have h3 := card_insert_le a (insert b (I ∪ O))
    have h4 := card_insert_le w (insert a (insert b (I ∪ O)))
    have h5 := card_insert_le h (insert w (insert a (insert b (I ∪ O))))
    simp only [S,card_compl,E]; omega
  have either : At R i k D a ∨ At R i k D b := by
    rcases dir ht anb with ab | ba
    · exact marked_pair R ht i k pos D S a b ab (elig oa) (elig ob) sa sb (fun _ h => avail h) room
    · exact (marked_pair R ht i k pos D S b a ba (elig ob) (elig oa) sb sa (fun _ h => avail h) room).symm
  exact either.elim (fun e => ⟨a,(mem_nb.mp oa).2,e⟩) (fun e => ⟨b,(mem_nb.mp ob).2,e⟩)

/-- Sumner's numerical bound on the five-vertex spine, with n=i+k+r+s+5. -/
theorem five_sumner_bound (R : V → V → Prop) (ht : Tournament R) (i k r s : ℕ) (pos : 0 < i)
    (size : 2*(i+k+r+s+5)-2 ≤ Fintype.card V) : ContainsFive R i k r s :=
  five_from_degrees R ht i k r s pos (by omega) (by omega)

theorem twelve_in_fifteen (R : V → V → Prop) (ht : Tournament R)
    (size : 15 ≤ Fintype.card V) : ContainsFive R 2 1 4 0 :=
  five_from_degrees R ht 2 1 4 0 (by decide) (by omega) (by omega)

end SumnerLocal.MixedBrooms.MixedCentre
