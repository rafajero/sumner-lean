import Sumner_OutLeaf
import Sumner_RootDegrees

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.OutLeaf
open Finset Graft
variable {V : Type} [Fintype V]

private noncomputable def layout : Labels ↪ Fin 3 ⊕ (Fin 2 ⊕ Fin 6) :=
  ⟨Sum.elim ([.inr (.inr 0),.inr (.inr 2),.inr (.inl 0),.inr (.inl 1),.inl 0,.inl 1,.inl 2].get)
    ([.inr (.inr 1),.inr (.inr 3),.inr (.inr 4),.inr (.inr 5)].get),by decide⟩

/-- Reserve two distinct out-neighbors of b before finding the incoming stem. -/
theorem high (R : V → V → Prop) (ht : Tournament R) {b t : V} (bt : R b t)
    (many : 5 ≤ (nb (rev R) b).card) (exit : 2 ≤ (nb R b).card)
    (room : 14 ≤ Fintype.card V) : Copy arm V R t := by
  classical
  let P := nb (rev R) b
  change 5 ≤ P.card at many
  have tB : t ∈ nb R b := (mem_nb R b t).mpr bt
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((nb R b).erase t).card by rw [card_erase_of_mem tB]; omega)
  have bx := (mem_nb R b x).mp (mem_erase.mp hx).2
  have tx : t ≠ x := (mem_erase.mp hx).1.symm
  let three : Fin 3 ↪ V := ⟨[b,t,x].get,List.nodup_iff_injective_get.mp (by
    simp [List.nodup_cons,((ht _ _).mp bt).1,((ht _ _).mp bx).1,tx])⟩
  let D := ({b,t,x} : Finset V)ᶜ
  have sub : P ⊆ D := by
    intro i hi
    have ib := (mem_nb (rev R) b i).mp hi
    have it : i ≠ t := fun eq => ((ht _ _).mp bt).2 (eq ▸ ib)
    have ix : i ≠ x := fun eq => ((ht _ _).mp bx).2 (eq ▸ ib)
    simpa [D] using And.intro ((ht _ _).mp ib).1 (And.intro it ix)
  have marks : 5 ≤ (restrictMarks D P).card := by rw [card_restrict,inter_eq_right.mpr sub]; exact many
  have space : 11 ≤ D.card := by
    simp [D,Finset.card_compl,Finset.card_insert_of_not_mem,((ht _ _).mp bt).1,((ht _ _).mp bx).1,tx]; omega
  let rel (i j : {v // v ∈ D}) := R i.val j.val
  obtain ⟨s,sm,copy⟩ := short_run 1 _ rel (induced ht D) (restrictMarks D P) marks (by simpa using space)
  obtain ⟨l,k,sep,root,chain,pg,pc,yg,ac,bc,cz⟩ := Run.witness_iff.mpr copy
  let old := combine l k sep
  let val : {v // v ∈ D} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have apart (i : Fin 3) (j) : three i ≠ (old.trans val) j := by
    have hj := (old j).property
    change (old j).val ∈ ({b,t,x} : Finset V)ᶜ at hj
    have inList : three i ∈ [b,t,x] := List.get_mem _ _ _
    intro eq
    apply (mem_compl.mp hj)
    change three i = (old j).val at eq
    rw [← eq]; simpa using inList
  let f := layout.trans (combine three (old.trans val) apart)
  have sb : R (l 1).val b := by
    rw [show l 1 = s from root]
    exact (mem_nb (rev R) b _).mp (mem_filter.mp sm).2
  exact pack f ⟨pg,yg,chain 0,sb,bt,bx⟩ pc ac bc cz

/-- Attach the four side labels outside a prescribed frame. -/
theorem fill_frame (R : V → V → Prop) (ht : Tournament R) (e : Fin 7 ↪ V)
    (sk : Frame R e) (yp : R (e 1) (e 0)) (many : 10 ≤ (nb R (e 0)).card) :
    Copy arm V R (e 5) := by
  classical
  let B := nb R (e 0)
  let U := univ.image e
  let D := B \ U
  have sub : B ∩ U ⊆ ((univ.erase (0 : Fin 7)).erase 1).image e := by
    intro z hz; obtain ⟨zb,zu⟩ := mem_inter.mp hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp zu
    have pi := (mem_nb R (e 0) (e i)).mp zb
    refine mem_image.mpr ⟨i,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩,rfl⟩
    · rintro rfl; exact ((ht _ _).mp yp).2 pi
    · rintro rfl; exact ((ht _ _).mp pi).1 rfl
  have cap : (B ∩ U).card ≤ 5 :=
    (card_le_card sub).trans (card_image_le.trans_eq (by decide))
  have enough : 5 ≤ D.card := by
    have := card_sdiff_add_card_inter B U
    change 10 ≤ B.card at many; change 5 ≤ (B \ U).card; omega
  obtain ⟨c,hc,h₁,h₂⟩ := degrees_on R ht D 2 1 (by omega)
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp h₁
  obtain ⟨z,hz⟩ := card_pos.mp h₂
  obtain ⟨ad,ac⟩ := mem_filter.mp ha
  obtain ⟨bd,bc⟩ := mem_filter.mp hb
  obtain ⟨zd,cz⟩ := mem_filter.mp hz
  have az : a ≠ z := fun eq => ((ht _ _).mp cz).2 (eq ▸ ac)
  have bz : b ≠ z := fun eq => ((ht _ _).mp cz).2 (eq ▸ bc)
  let q : Fin 4 ↪ V := ⟨[c,a,b,z].get,List.nodup_iff_injective_get.mp (by
    simp [List.nodup_cons,((ht _ _).mp ac).1.symm,((ht _ _).mp bc).1.symm,((ht _ _).mp cz).1,ab,az,bz])⟩
  have qd (i : Fin 4) : q i ∈ D := by
    have h : q i ∈ [c,a,b,z] := List.get_mem _ _ _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with he|he|he|he <;> rw [he] <;> assumption
  let f := combine e q (by
    intro i j eq; apply (mem_sdiff.mp (qd j)).2
    exact mem_image.mpr ⟨i,mem_univ _,eq⟩)
  exact pack f sk ((mem_nb _ _ _).mp (mem_sdiff.mp hc).1) ac bc cz

/-- If no vertex of indegree at least five and outdegree at least two
sends an edge into M, each marked vertex dominating another mark has ample outdegree. -/
theorem rich_marks (R : V → V → Prop) (ht : Tournament R) (M : Finset V)
    (room : 16 ≤ Fintype.card V)
    (none : ¬ ∃ b t, t ∈ M ∧ R b t ∧ 5 ≤ (nb (rev R) b).card ∧ 2 ≤ (nb R b).card)
    {p g : V} (pm : p ∈ M) (gm : g ∈ M) (pg : R p g) : 11 ≤ (nb R p).card := by
  classical
  have balance := RootDegrees.degree_total R ht p
  have enough : 2 ≤ (nb R p).card := by
    by_contra small
    let P := nb (rev R) p
    have n : 14 ≤ P.card := by change 14 ≤ (nb (rev R) p).card; omega
    obtain ⟨b,bP,hi,ho⟩ := degrees_on R ht P 5 2 (by omega)
    have lift (E : V → V → Prop) : P.filter (fun v => E b v) ⊆ nb E b :=
      fun v h => (mem_nb E b v).mpr (mem_filter.mp h).2
    exact none ⟨b,p,pm,(mem_nb (rev R) p b).mp bP,hi.trans (card_le_card (lift (rev R))),
      ho.trans (card_le_card (lift R))⟩
  have small : ¬ 5 ≤ (nb (rev R) p).card := fun h => none ⟨p,g,gm,pg,h,enough⟩
  omega

/-- Seven marks suffice at order sixteen, even after reversing the private leaf. -/
theorem marked_arm : Guaranteed (Copy arm) 7 16 := by
  classical
  intro V _ R ht M hm hn
  by_cases available : ∃ b t, t ∈ M ∧ R b t ∧ 5 ≤ (nb (rev R) b).card ∧ 2 ≤ (nb R b).card
  · obtain ⟨b,t,tm,bt,hi,ho⟩ := available
    exact ⟨t,tm,high R ht bt hi ho (by omega)⟩
  obtain ⟨e,inside,⟨pg,yg,gu,ub,bt,_⟩,yp⟩ := seven R ht M hm
  have pRich := rich_marks R ht M hn available (inside 0) (inside 2) pg
  have bRich := rich_marks R ht M hn available (inside 4) (inside 5) bt
  let U := univ.image e
  have count : U.card ≤ 7 := card_image_le.trans_eq (by simp)
  have rem := card_sdiff_add_card_inter (nb R (e 4)) U
  have cap := card_le_card (inter_subset_right (nb R (e 4)) U)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (nb R (e 4) \ U).card by omega)
  have bx := (mem_nb R (e 4) x).mp (mem_sdiff.mp hx).1
  have free (i) : e i ≠ x := fun eq => (mem_sdiff.mp hx).2 (mem_image.mpr ⟨i,mem_univ _,eq⟩)
  let f := e.trans (Equiv.swap (e 6) x).toEmbedding
  have fix (i : Fin 7) (h : i ≠ 6) : f i = e i :=
    Equiv.swap_apply_of_ne_of_ne (fun eq => h (e.injective eq)) (free i)
  have atSix : f 6 = x := Equiv.swap_apply_left _ _
  have z₀ := fix 0 (by decide); have z₁ := fix 1 (by decide)
  have z₂ := fix 2 (by decide); have z₃ := fix 3 (by decide)
  have z₄ := fix 4 (by decide); have z₅ := fix 5 (by decide)
  refine ⟨f 5,z₅ ▸ inside 5,fill_frame R ht f ?_ (by simpa only [z₀,z₁] using yp) ?_⟩
  · unfold Frame
    simpa only [z₀,z₁,z₂,z₃,z₄,z₅,atSix] using And.intro pg ⟨yg,gu,ub,bt,bx⟩
  · rw [z₀]; omega

theorem exact_marks (m N : ℕ) (space : 16 ≤ N) : Guaranteed (Copy arm) m N ↔ 7 ≤ m := by
  refine ⟨necessary,?_⟩
  intro enough U _ R ht M hm hn
  exact marked_arm U R ht M (enough.trans hm) (space.trans hn)

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.OutLeaf
