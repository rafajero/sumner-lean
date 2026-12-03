import Sumner_MixedBrooms

/-! Three permitted positions for the end of a five-vertex branch.
Round 9 supplies the definition of the tree and the degree-count lemma. -/

namespace SumnerLocal.MixedBrooms.ThreeChoices
open Finset
variable {V : Type} [Fintype V]

private theorem direction {R : V → V → Prop} (ht : Tournament R) {a b : V} (d : a ≠ b) :
    R a b ∨ R b a := by
  by_cases e : R a b
  · exact Or.inl e
  · exact Or.inr ((ht b a).mpr ⟨d.symm,e⟩)

/-- Order the three members of S along a directed path. -/
private theorem path_three (R : V → V → Prop) (ht : Tournament R) (S : Finset V)
    [DecidableEq V] (hs : S.card = 3) :
    ∃ a b c : V, S = {a,b,c} ∧ [a,b,c].Nodup ∧ R a b ∧ R b c := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp hs
  have ba := ab.symm
  have ca := ac.symm
  have cb := bc.symm
  rcases direction ht ab with hab | hba
  · rcases direction ht bc with hbc | hcb
    · exact ⟨a,b,c,rfl,by simp [List.nodup_cons, *],hab,hbc⟩
    · rcases direction ht ac with hac | hca
      · refine ⟨a,c,b,by ext i; simp [or_comm,or_left_comm,or_assoc],by simp [List.nodup_cons, *],hac,hcb⟩
      · refine ⟨c,a,b,by ext i; simp [or_comm,or_left_comm,or_assoc],by simp [List.nodup_cons, *],hca,hab⟩
  · rcases direction ht ac with hac | hca
    · refine ⟨b,a,c,by ext i; simp [or_comm,or_left_comm,or_assoc],by simp [List.nodup_cons, *],hba,hac⟩
    · rcases direction ht bc with hbc | hcb
      · refine ⟨b,c,a,by ext i; simp [or_comm,or_left_comm,or_assoc],by simp [List.nodup_cons, *],hbc,hca⟩
      · refine ⟨c,b,a,by ext i; simp [or_comm,or_left_comm,or_assoc],by simp [List.nodup_cons, *],hcb,hba⟩

/-- Index the permitted triple by 0,1,2 and its complement by 3,4,5.
Both triples have been ordered along paths. The 20 leaves supply explicit
witnesses (c,p,g,x,y); each split inspects a single tournament arc. -/
private theorem indexed (R : Fin 6 → Fin 6 → Prop) (ht : Tournament R)
    (h01 : R 0 1) (h12 : R 1 2) (h34 : R 3 4) (h45 : R 4 5) :
    ∃ c p g x y : Fin 6, [c,p,g,x,y].Nodup ∧ g.val < 3 ∧
      R c p ∧ R p g ∧ R c x ∧ R c y := by
  rcases direction ht (a := 0) (b := 4) (by decide) with h04 | h40
  · rcases direction ht (a := 0) (b := 3) (by decide) with h03 | h30
    · exact ⟨0,1,2,3,4,by decide,by decide,h01,h12,h03,h04⟩
    · rcases direction ht (a := 1) (b := 3) (by decide) with h13 | h31
      · rcases direction ht (a := 1) (b := 4) (by decide) with h14 | h41
        · exact ⟨1,3,0,2,4,by decide,by decide,h13,h30,h12,h14⟩
        · rcases direction ht (a := 0) (b := 2) (by decide) with h02 | h20
          · rcases direction ht (a := 1) (b := 5) (by decide) with h15 | h51
            · exact ⟨1,3,0,2,5,by decide,by decide,h13,h30,h12,h15⟩
            · rcases direction ht (a := 0) (b := 5) (by decide) with h05 | h50
              · exact ⟨0,1,2,4,5,by decide,by decide,h01,h12,h04,h05⟩
              · rcases direction ht (a := 3) (b := 5) (by decide) with h35 | h53
                · exact ⟨3,0,1,4,5,by decide,by decide,h30,h01,h34,h35⟩
                · exact ⟨5,0,2,1,3,by decide,by decide,h50,h02,h51,h53⟩
          · rcases direction ht (a := 2) (b := 4) (by decide) with h24 | h42
            · rcases direction ht (a := 2) (b := 3) (by decide) with h23 | h32
              · exact ⟨2,0,1,3,4,by decide,by decide,h20,h01,h23,h24⟩
              · exact ⟨3,0,1,2,4,by decide,by decide,h30,h01,h32,h34⟩
            · exact ⟨4,2,0,1,5,by decide,by decide,h42,h20,h41,h45⟩
      · exact ⟨3,1,2,0,4,by decide,by decide,h31,h12,h30,h34⟩
  · rcases direction ht (a := 1) (b := 4) (by decide) with h14 | h41
    · rcases direction ht (a := 1) (b := 3) (by decide) with h13 | h31
      · exact ⟨1,4,0,2,3,by decide,by decide,h14,h40,h12,h13⟩
      · rcases direction ht (a := 0) (b := 2) (by decide) with h02 | h20
        · rcases direction ht (a := 0) (b := 5) (by decide) with h05 | h50
          · rcases direction ht (a := 0) (b := 3) (by decide) with h03 | h30
            · exact ⟨0,1,2,3,5,by decide,by decide,h01,h12,h03,h05⟩
            · exact ⟨3,0,2,1,4,by decide,by decide,h30,h02,h31,h34⟩
          · rcases direction ht (a := 1) (b := 5) (by decide) with h15 | h51
            · exact ⟨1,4,0,2,5,by decide,by decide,h14,h40,h12,h15⟩
            · rcases direction ht (a := 3) (b := 5) (by decide) with h35 | h53
              · exact ⟨3,1,2,4,5,by decide,by decide,h31,h12,h34,h35⟩
              · exact ⟨5,0,2,1,3,by decide,by decide,h50,h02,h51,h53⟩
        · rcases direction ht (a := 2) (b := 3) (by decide) with h23 | h32
          · rcases direction ht (a := 2) (b := 4) (by decide) with h24 | h42
            · exact ⟨2,0,1,3,4,by decide,by decide,h20,h01,h23,h24⟩
            · exact ⟨4,0,1,2,5,by decide,by decide,h40,h01,h42,h45⟩
          · exact ⟨3,2,0,1,4,by decide,by decide,h32,h20,h31,h34⟩
    · exact ⟨4,1,2,0,5,by decide,by decide,h41,h12,h40,h45⟩

/-- On two disjoint triples, the terminal g can be chosen in the first one. -/
theorem marked_triples (R : V → V → Prop) (ht : Tournament R) (B D : Finset V)
    (cb : B.card = 3) (cd : D.card = 3) (dis : Disjoint B D) :
    ∃ c p g x y : V, [c,p,g,x,y].Nodup ∧ g ∈ B ∧
      (∀ v ∈ [c,p,g,x,y], v ∈ B ∨ v ∈ D) ∧ R c p ∧ R p g ∧ R c x ∧ R c y := by
  classical
  obtain ⟨a,b,c,hB,abc,ab,bc⟩ := path_three R ht B cb
  obtain ⟨d,e,f,hD,def',de,ef⟩ := path_three R ht D cd
  let L := [a,b,c,d,e,f]
  let v : Fin 6 → V := fun i => L.get i
  have cross : ∀ i ∈ [a,b,c], ∀ j ∈ [d,e,f], i ≠ j := by
    intro i hi j hj eq
    have iB : i ∈ B := by simpa [hB] using hi
    have jD : j ∈ D := by simpa [hD] using hj
    exact disjoint_left.mp dis iB (eq ▸ jD)
  have nodup : L.Nodup := List.nodup_append.mpr ⟨abc,def',List.disjoint_iff_ne.mpr cross⟩
  have inj : Function.Injective v := List.nodup_iff_injective_get.mp nodup
  let rel (i j : Fin 6) := R (v i) (v j)
  have tour : Tournament rel := by
    intro i j
    change R (v i) (v j) ↔ i ≠ j ∧ ¬ R (v j) (v i)
    rw [ht]
    exact and_congr_left (fun _ => not_congr inj.eq_iff)
  obtain ⟨q,p,g,x,y,nd,hg,qp,pg,qx,qy⟩ := indexed rel tour ab bc de ef
  have allowed : v g ∈ B := by
    have gi : g = 0 ∨ g = 1 ∨ g = 2 := by
      simp only [Fin.ext_iff]; change g.val = 0 ∨ g.val = 1 ∨ g.val = 2; omega
    rcases gi with rfl | rfl | rfl
    · change a ∈ B; simp [hB]
    · change b ∈ B; simp [hB]
    · change c ∈ B; simp [hB]
  have inside (i : Fin 6) : v i ∈ B ∨ v i ∈ D := by
    have h : v i ∈ L := List.get_mem L i.val i.isLt
    simpa [L,hB,hD,or_assoc] using h
  refine ⟨v q,v p,v g,v x,v y,List.Nodup.map inj nd,allowed,?_,qp,pg,qx,qy⟩
  intro t ht'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht'
  rcases ht' with h | h | h | h | h
  · exact h ▸ inside q
  · exact h ▸ inside p
  · exact h ▸ inside g
  · exact h ▸ inside x
  · exact h ▸ inside y

/-- The possible endpoints, without prescribing the other four roles. -/
def CanEnd (R : V → V → Prop) (g : V) : Prop :=
  ∃ c p x y : V, [c,p,g,x,y].Nodup ∧ R c p ∧ R p g ∧ R c x ∧ R c y

/-- At least four distinct vertices of every six-vertex tournament can be g. -/
theorem four_endpoints (R : V → V → Prop) (ht : Tournament R)
    (six : Fintype.card V = 6) [DecidablePred (CanEnd R)] :
    4 ≤ (univ.filter (CanEnd R)).card := by
  classical
  let E := univ.filter (CanEnd R)
  by_contra! small
  change E.card < 4 at small
  have room : 3 ≤ Eᶜ.card := by rw [card_compl,six]; omega
  obtain ⟨B,hB,cb⟩ := le_card_iff_exists_subset_card.mp room
  have cd : Bᶜ.card = 3 := by rw [card_compl,six,cb]
  have dis : Disjoint B Bᶜ := disjoint_left.mpr (fun _ m n => (mem_compl.mp n) m)
  obtain ⟨c,p,g,x,y,nd,hg,_,cp,pg,cx,cy⟩ := marked_triples R ht B Bᶜ cb cd dis
  have good : CanEnd R g := ⟨c,p,x,y,nd,cp,pg,cx,cy⟩
  exact (mem_compl.mp (hB hg)) (mem_filter.mpr ⟨mem_univ _,good⟩)

/-- In the transitive tournament on six vertices, neither 0 nor 1 can be
the end of a directed path of length two. These two permitted positions
therefore do not suffice for the branch. -/
theorem two_choices_fail : Tournament (fun i j : Fin 6 => i < j) ∧
    ¬ ∃ c p g x y : Fin 6, [c,p,g,x,y].Nodup ∧ g.val < 2 ∧
      c < p ∧ p < g ∧ c < x ∧ c < y := by
  constructor
  · intro i j
    change i.val < j.val ↔ i ≠ j ∧ ¬ j.val < i.val
    rw [Ne,Fin.ext_iff]; omega
  · rintro ⟨c,p,g,_,_,_,hg,cp,pg,_,_⟩
    change c.val < p.val at cp
    change p.val < g.val at pg
    omega

/-- Reserve the private leaves and three extra outneighbors of h.
Three unused vertices complete the six-set on which marked_triples applies. -/
theorem from_degrees (R : V → V → Prop) (ht : Tournament R) (r s : ℕ)
    (space : r+s+7 ≤ Fintype.card V)
    (degrees : 2*r-1 + (2*(s+3)-1) < Fintype.card V) : Contains R r s := by
  classical
  obtain ⟨h,hi,ho⟩ := score R ht r (s+3) degrees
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
  have cb : B.card = 3 := by change (A \ O).card = 3; rw [card_sdiff hO,ca,co]; omega
  let W := insert h (I ∪ A)
  have room : 3 ≤ Wᶜ.card := by
    have u := card_union_le I A
    have t := card_insert_le h (I ∪ A)
    rw [card_compl]
    change 3 ≤ Fintype.card V - (insert h (I ∪ A)).card
    omega
  obtain ⟨D,hD,cd⟩ := le_card_iff_exists_subset_card.mp room
  have din {a} (m : a ∈ D) : a ∉ insert h (I ∪ A) := mem_compl.mp (hD m)
  have dis : Disjoint B D := by
    apply disjoint_left.mpr
    intro a hb hd
    exact din hd (mem_insert.mpr (Or.inr (mem_union_right _ (mem_sdiff.mp hb).1)))
  obtain ⟨c,p,g,x,y,nd,hg,cover,cp,pg,cx,cy⟩ := marked_triples R ht B D cb cd dis
  refine ⟨c,p,g,x,y,nd,?_,outgoing _ (mem_sdiff.mp hg).1,cp,pg,cx,cy⟩
  intro a ha
  rcases cover a ha with b | d
  · obtain ⟨m,o⟩ := mem_sdiff.mp b
    exact ⟨fun eq => ah (eq ▸ m),apart _ m,o⟩
  · have outside := din d
    simp only [mem_insert,mem_union,not_or] at outside
    exact ⟨outside.1,outside.2.1,fun m => outside.2.2 (hO m)⟩

/-- Write n = r+s+6. With arbitrary leaf directions, max(n+1,2n-6)
host vertices suffice, including the small orders. -/
theorem mixed_broom_bound (R : V → V → Prop) (ht : Tournament R) (r s : ℕ)
    (size : max (r+s+7) (2*(r+s+6)-6) ≤ Fintype.card V) : Contains R r s :=
  from_degrees R ht r s (by omega) (by omega)

/-- If r is positive, max(n+1,2n-7) vertices suffice. -/
theorem mixed_broom_incoming_bound (R : V → V → Prop) (ht : Tournament R) (r s : ℕ)
    (inward : 0 < r) (size : max (r+s+7) (2*(r+s+6)-7) ≤ Fintype.card V) :
    Contains R r s := from_degrees R ht r s (by omega) (by omega)

end SumnerLocal.MixedBrooms.ThreeChoices
