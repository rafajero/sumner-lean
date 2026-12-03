import Sumner_SevenSkeleton

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite
open Finset Graft
variable {V : Type} [Fintype V]

noncomputable abbrev Labels := Fin 7 ⊕ Fin 4
noncomputable abbrev onSpine (i : Fin 7) : Labels := .inl i
noncomputable abbrev onStar (i : Fin 4) : Labels := .inr i

/-- Seven skeleton labels followed by c,a,b,z; root u₃ is skeleton label 5. -/
noncomputable def arm : Shape :=
  ⟨Labels,inferInstance,onSpine 5,fun i j => (i,j) ∈
    [(onSpine 0,onSpine 2),(onSpine 1,onSpine 2),(onSpine 2,onSpine 3),
     (onSpine 3,onSpine 4),(onSpine 4,onSpine 5),(onSpine 6,onSpine 4),
     (onSpine 0,onStar 0),(onStar 1,onStar 0),(onStar 2,onStar 0),(onStar 0,onStar 3)]⟩

private theorem pack {R : V → V → Prop} (f : Labels ↪ V)
    (sk : Skeleton R (fun i => f (onSpine i)))
    (pc : R (f (onSpine 0)) (f (onStar 0))) (ac : R (f (onStar 1)) (f (onStar 0)))
    (bc : R (f (onStar 2)) (f (onStar 0))) (cz : R (f (onStar 0)) (f (onStar 3))) :
    Copy arm V R (f (onSpine 5)) := by
  obtain ⟨pg,yg,gu,ub,bt,xb⟩ := sk
  refine ⟨f,rfl,?_⟩
  intro i j edge
  simp only [arm,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at edge
  rcases edge with h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> assumption

/-- Map the eleven labels to the reserved triple (u₂,u₃,x), the path (g,u₁),
and last round's six core labels (p,c,y,a,b,z). -/
private noncomputable def layout : Labels ↪ Fin 3 ⊕ (Fin 2 ⊕ Fin 6) :=
  ⟨Sum.elim ([.inr (.inr 0),.inr (.inr 2),.inr (.inl 0),.inr (.inl 1),.inl 0,.inl 1,.inl 2].get)
    ([.inr (.inr 1),.inr (.inr 3),.inr (.inr 4),.inr (.inr 5)].get),by decide⟩

private theorem high (R : V → V → Prop) (ht : Tournament R) {b t : V} (bt : R b t)
    (many : 6 ≤ (nb (rev R) b).card) (room : 14 ≤ Fintype.card V) : Copy arm V R t := by
  classical
  let P := nb (rev R) b
  change 6 ≤ P.card at many
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by omega)
  have xb := (mem_nb (rev R) b x).mp hx
  have bx := ((ht _ _).mp xb).1.symm
  have tx : t ≠ x := fun eq => ((ht _ _).mp bt).2 (eq ▸ xb)
  let three : Fin 3 ↪ V := ⟨[b,t,x].get,List.nodup_iff_injective_get.mp (by
    simp [List.nodup_cons,((ht _ _).mp bt).1,bx,tx])⟩
  let D := ({b,t,x} : Finset V)ᶜ
  let Q := P.erase x
  have sub : Q ⊆ D := by
    intro i hi
    obtain ⟨ix,ip⟩ := mem_erase.mp hi
    have ib := (mem_nb (rev R) b i).mp ip
    have it : i ≠ t := fun eq => ((ht _ _).mp bt).2 (eq ▸ ib)
    simpa [D] using And.intro ((ht _ _).mp ib).1 (And.intro it ix)
  have marks : 5 ≤ (restrictMarks D Q).card := by
    rw [card_restrict,inter_eq_right.mpr sub]; change 5 ≤ (P.erase x).card
    rw [card_erase_of_mem hx]; change 6 ≤ P.card at many; omega
  have space : 11 ≤ D.card := by
    simp [D,Finset.card_compl,Finset.card_insert_of_not_mem,((ht _ _).mp bt).1,bx,tx]; omega
  let rel (i j : {v // v ∈ D}) := R i.val j.val
  obtain ⟨s,sm,copy⟩ := short_run 1 _ rel (induced ht D) (restrictMarks D Q) marks (by simpa using space)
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
    exact (mem_nb (rev R) b _).mp (mem_erase.mp (mem_filter.mp sm).2).2
  exact pack f ⟨pg,yg,chain 0,sb,bt,xb⟩ pc ac bc cz

private theorem low (R : V → V → Prop) (ht : Tournament R) (e : Fin 7 ↪ V)
    (sk : Skeleton R e) (yp : R (e 1) (e 0)) (many : 10 ≤ (nb R (e 0)).card) :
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

/-- Seven marks suffice to place u₃ for this eleven-vertex arm. -/
theorem marked_arm : Guaranteed (Copy arm) 7 16 := by
  classical
  intro V _ R ht M hm hn
  obtain ⟨e,em,sk,yp⟩ := seven R ht M hm
  have pg := sk.1
  by_cases big : 6 ≤ (nb (rev R) (e 0)).card
  · exact ⟨e 2,em _,high R ht pg big (by omega)⟩
  · have part : (nb R (e 0))ᶜ = insert (e 0) (nb (rev R) (e 0)) := by
      ext v; simp only [mem_compl,mem_insert,mem_nb]
      by_cases eq : v=e 0
      · subst v; simp [show ¬ R (e 0) (e 0) from fun h => ((ht _ _).mp h).1 rfl]
      · simp [eq,rev,ht v (e 0)]
    have no : e 0 ∉ nb (rev R) (e 0) := fun h => ((ht _ _).mp ((mem_nb (rev R) _ _).mp h)).1 rfl
    have hc := congrArg Finset.card part
    rw [card_compl,card_insert_of_not_mem no] at hc
    exact ⟨e 5,em _,low R ht e sk yp (by omega)⟩

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite
