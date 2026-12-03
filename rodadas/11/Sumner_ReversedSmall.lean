import Sumner_ReversedSpine

/-! Exact small-order endpoint counts for two outward leaves. -/
namespace SumnerLocal.MixedBrooms.ReversedSpine
open Finset
variable {V : Type} [Fintype V]

private theorem dir {R : V → V → Prop} (ht : Tournament R) {a b : V} (ne : a ≠ b) :
    R a b ∨ R b a := by
  by_cases e : R a b
  · exact Or.inl e
  · exact Or.inr ((ht b a).mpr ⟨ne.symm,e⟩)

/-- On five vertices with 0→1 and 2→3, g can avoid vertex 4.
Each leaf supplies (c,p,g,x,y); four arc checks and distinctness suffice. -/
private theorem five_indexed (R : Fin 5 → Fin 5 → Prop) (ht : Tournament R)
    (h01 : R 0 1) (h23 : R 2 3) :
    ∃ c p g x y : Fin 5, [p,c,g,x,y].Nodup ∧ g.val < 4 ∧
      R p c ∧ R p g ∧ R c x ∧ R c y := by
  rcases dir ht (a := 0) (b := 2) (by decide) with h02 | h20
  · rcases dir ht (a := 1) (b := 4) (by decide) with h14 | h41
    · rcases dir ht (a := 0) (b := 3) (by decide) with h03 | h30
      · rcases dir ht (a := 2) (b := 4) (by decide) with h24 | h42
        · exact ⟨2,0,1,3,4,by decide,by decide,h02,h01,h23,h24⟩
        · rcases dir ht (a := 3) (b := 4) (by decide) with h34 | h43
          · rcases dir ht (a := 1) (b := 3) (by decide) with h13 | h31
            · exact ⟨1,0,2,3,4,by decide,by decide,h01,h02,h13,h14⟩
            · exact ⟨3,0,2,1,4,by decide,by decide,h03,h02,h31,h34⟩
          · rcases dir ht (a := 0) (b := 4) (by decide) with h04 | h40
            · exact ⟨4,0,1,2,3,by decide,by decide,h04,h01,h42,h43⟩
            · exact ⟨0,4,2,1,3,by decide,by decide,h40,h42,h01,h03⟩
      · rcases dir ht (a := 1) (b := 3) (by decide) with h13 | h31
        · exact ⟨1,0,2,3,4,by decide,by decide,h01,h02,h13,h14⟩
        · rcases dir ht (a := 3) (b := 4) (by decide) with h34 | h43
          · rcases dir ht (a := 1) (b := 2) (by decide) with h12 | h21
            · exact ⟨1,3,0,2,4,by decide,by decide,h31,h30,h12,h14⟩
            · exact ⟨3,2,1,0,4,by decide,by decide,h23,h21,h30,h34⟩
          · rcases dir ht (a := 0) (b := 4) (by decide) with h04 | h40
            · exact ⟨0,3,1,2,4,by decide,by decide,h30,h31,h02,h04⟩
            · exact ⟨0,4,3,1,2,by decide,by decide,h40,h43,h01,h02⟩
    · rcases dir ht (a := 0) (b := 4) (by decide) with h04 | h40
      · rcases dir ht (a := 2) (b := 4) (by decide) with h24 | h42
        · exact ⟨2,0,1,3,4,by decide,by decide,h02,h01,h23,h24⟩
        · rcases dir ht (a := 0) (b := 3) (by decide) with h03 | h30
          · exact ⟨4,0,3,1,2,by decide,by decide,h04,h03,h41,h42⟩
          · rcases dir ht (a := 3) (b := 4) (by decide) with h34 | h43
            · exact ⟨4,3,0,1,2,by decide,by decide,h34,h30,h41,h42⟩
            · exact ⟨4,0,1,2,3,by decide,by decide,h04,h01,h42,h43⟩
      · rcases dir ht (a := 2) (b := 4) (by decide) with h24 | h42
        · exact ⟨2,0,1,3,4,by decide,by decide,h02,h01,h23,h24⟩
        · rcases dir ht (a := 3) (b := 4) (by decide) with h34 | h43
          · rcases dir ht (a := 0) (b := 3) (by decide) with h03 | h30
            · exact ⟨0,4,1,2,3,by decide,by decide,h40,h41,h02,h03⟩
            · exact ⟨4,3,0,1,2,by decide,by decide,h34,h30,h41,h42⟩
          · exact ⟨0,4,3,1,2,by decide,by decide,h40,h43,h01,h02⟩
  · rcases dir ht (a := 3) (b := 4) (by decide) with h34 | h43
    · rcases dir ht (a := 1) (b := 2) (by decide) with h12 | h21
      · rcases dir ht (a := 1) (b := 3) (by decide) with h13 | h31
        · rcases dir ht (a := 1) (b := 4) (by decide) with h14 | h41
          · rcases dir ht (a := 0) (b := 3) (by decide) with h03 | h30
            · exact ⟨1,0,3,2,4,by decide,by decide,h01,h03,h12,h14⟩
            · exact ⟨3,1,2,0,4,by decide,by decide,h13,h12,h30,h34⟩
          · rcases dir ht (a := 2) (b := 4) (by decide) with h24 | h42
            · exact ⟨2,1,3,0,4,by decide,by decide,h12,h13,h20,h24⟩
            · exact ⟨2,4,1,0,3,by decide,by decide,h42,h41,h20,h23⟩
        · exact ⟨3,2,0,1,4,by decide,by decide,h23,h20,h31,h34⟩
      · rcases dir ht (a := 0) (b := 4) (by decide) with h04 | h40
        · exact ⟨0,2,3,1,4,by decide,by decide,h20,h23,h01,h04⟩
        · rcases dir ht (a := 1) (b := 4) (by decide) with h14 | h41
          · rcases dir ht (a := 1) (b := 3) (by decide) with h13 | h31
            · exact ⟨1,2,0,3,4,by decide,by decide,h21,h20,h13,h14⟩
            · exact ⟨3,2,0,1,4,by decide,by decide,h23,h20,h31,h34⟩
          · rcases dir ht (a := 2) (b := 4) (by decide) with h24 | h42
            · exact ⟨4,2,3,0,1,by decide,by decide,h24,h23,h40,h41⟩
            · exact ⟨2,4,0,1,3,by decide,by decide,h42,h40,h21,h23⟩
    · rcases dir ht (a := 2) (b := 4) (by decide) with h24 | h42
      · rcases dir ht (a := 0) (b := 4) (by decide) with h04 | h40
        · exact ⟨0,2,3,1,4,by decide,by decide,h20,h23,h01,h04⟩
        · rcases dir ht (a := 1) (b := 2) (by decide) with h12 | h21
          · rcases dir ht (a := 1) (b := 4) (by decide) with h14 | h41
            · exact ⟨4,1,2,0,3,by decide,by decide,h14,h12,h40,h43⟩
            · exact ⟨4,2,0,1,3,by decide,by decide,h24,h20,h41,h43⟩
          · exact ⟨4,2,1,0,3,by decide,by decide,h24,h21,h40,h43⟩
      · rcases dir ht (a := 0) (b := 4) (by decide) with h04 | h40
        · exact ⟨0,2,3,1,4,by decide,by decide,h20,h23,h01,h04⟩
        · rcases dir ht (a := 1) (b := 4) (by decide) with h14 | h41
          · rcases dir ht (a := 1) (b := 2) (by decide) with h12 | h21
            · exact ⟨4,1,2,0,3,by decide,by decide,h14,h12,h40,h43⟩
            · exact ⟨2,4,0,1,3,by decide,by decide,h42,h40,h21,h23⟩
          · exact ⟨2,4,1,0,3,by decide,by decide,h42,h41,h20,h23⟩

private theorem ordered_pair (R : V → V → Prop) (ht : Tournament R)
    (S : Finset V) [DecidableEq V] (two : S.card = 2) :
    ∃ a b : V, S = {a,b} ∧ a ≠ b ∧ R a b := by
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp two
  rcases dir ht ab with e | e
  · exact ⟨a,b,rfl,ab,e⟩
  · exact ⟨b,a,by ext i; simp [or_comm],ab.symm,e⟩

private theorem at_two {R : V → V → Prop} {p c g x y : V}
    (nd : [p,c,g,x,y].Nodup) (pc : R p c) (pg : R p g) (cx : R c x) (cy : R c y) :
    At R 2 (fun _ => True) g := by
  classical
  simp [List.nodup_cons] at nd
  obtain ⟨⟨npc,npg,npx,npy⟩,⟨ncg,ncx,ncy⟩,⟨ngx,ngy⟩,nxy⟩ := nd
  refine ⟨trivial,p,c,trivial,trivial,by simp [List.nodup_cons, *],pc,pg,{x,y},card_pair nxy,?_⟩
  intro z hz
  rcases mem_insert.mp hz with rfl | h
  · exact ⟨trivial,Ne.symm npx,Ne.symm ncx,Ne.symm ngx,cx⟩
  · have eq := mem_singleton.mp h
    subst z
    exact ⟨trivial,Ne.symm npy,Ne.symm ncy,Ne.symm ngy,cy⟩

/-- Four permitted vertices plus any fifth vertex suffice. -/
theorem four_allowed (R : V → V → Prop) (ht : Tournament R) (B : Finset V)
    (four : B.card = 4) (z : V) (outside : z ∉ B) :
    ∃ g ∈ B, At R 2 (fun _ => True) g := by
  classical
  obtain ⟨P,sub,cp⟩ := le_card_iff_exists_subset_card.mp (show 2 ≤ B.card by omega)
  let Q := B \ P
  have cq : Q.card = 2 := by rw [show Q = B \ P from rfl,card_sdiff sub,four,cp]
  obtain ⟨a,b,hp,ab,rab⟩ := ordered_pair R ht P cp
  obtain ⟨c,d,hq,cd,rcd⟩ := ordered_pair R ht Q cq
  have ma : a ∈ P := by simp [hp]
  have mb : b ∈ P := by simp [hp]
  have mc : c ∈ Q := by simp [hq]
  have md : d ∈ Q := by simp [hq]
  have cz := (mem_sdiff.mp mc).1
  have dz := (mem_sdiff.mp md).1
  have cn := (mem_sdiff.mp mc).2
  have dn := (mem_sdiff.mp md).2
  have distinct {u v : V} (m : u ∈ P) (n : v ∉ P) : u ≠ v := fun e => n (e ▸ m)
  have az' {u : V} (m : u ∈ B) : u ≠ z := fun e => outside (e ▸ m)
  let L := [a,b,c,d,z]
  let v : Fin 5 → V := fun i => L.get i
  have nd : L.Nodup := by
    simp [L,List.nodup_cons,ab,cd,distinct ma cn,distinct ma dn,distinct mb cn,distinct mb dn,
      az' (sub ma),az' (sub mb),az' cz,az' dz]
  have inj : Function.Injective v := List.nodup_iff_injective_get.mp nd
  let rel (i j : Fin 5) := R (v i) (v j)
  have tour : Tournament rel := by
    intro i j
    change R (v i) (v j) ↔ i ≠ j ∧ ¬ R (v j) (v i)
    rw [ht]
    exact and_congr_left (fun _ => not_congr inj.eq_iff)
  obtain ⟨q,p,g,x,y,apart,good,pc,pg,cx,cy⟩ := five_indexed rel tour rab rcd
  have wing : v g ∈ B := by
    have gi : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by
      simp only [Fin.ext_iff]; change g.val = 0 ∨ g.val = 1 ∨ g.val = 2 ∨ g.val = 3; omega
    rcases gi with rfl | rfl | rfl | rfl
    · exact sub ma
    · exact sub mb
    · exact cz
    · exact dz
  exact ⟨v g,wing,at_two (List.Nodup.map inj apart) pc pg cx cy⟩

/-- In order N≥5 the preceding lemma already gives at least N-3 endpoints. -/
theorem at_most_three_bad (R : V → V → Prop) (ht : Tournament R) (size : 5 ≤ Fintype.card V)
    [DecidablePred (At R 2 (fun _ => True))] :
    Fintype.card V - 3 ≤ (univ.filter (At R 2 (fun _ => True))).card := by
  classical
  let E := univ.filter (At R 2 (fun _ => True))
  by_contra! tooFew
  change E.card < Fintype.card V - 3 at tooFew
  obtain ⟨B,sub,cb⟩ := le_card_iff_exists_subset_card.mp (show 4 ≤ Eᶜ.card by rw [card_compl]; omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Bᶜ.card by rw [card_compl,cb]; omega)
  obtain ⟨g,hg,good⟩ := four_allowed R ht B cb z (mem_compl.mp hz)
  exact (mem_compl.mp (sub hg)) (mem_filter.mpr ⟨mem_univ _,good⟩)

/-- Even with seven vertices, a prescribed source cannot be g. -/
theorem source_obstruction (t : ℕ) : Tournament (fun i j : Fin 7 => i < j) ∧
    ¬ At (fun i j : Fin 7 => i < j) t (fun _ => True) 0 := by
  constructor
  · intro i j
    change i.val < j.val ↔ i ≠ j ∧ ¬ j.val < i.val
    rw [Ne,Fin.ext_iff]; omega
  · rintro ⟨_,p,_,_,_,_,_,pg,_⟩
    exact Nat.not_lt_zero p.val pg

end SumnerLocal.MixedBrooms.ReversedSpine
