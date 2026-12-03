import Sumner_RunFamily

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy
open Graft Finset Run
variable {V : Type} [Fintype V]

private theorem star4 (R : V → V → Prop) (ht : Tournament R) (D : Finset V) (h : 5 ≤ D.card) :
    ∃ c a b z : V, [c,a,b,z].Nodup ∧ (∀ x ∈ [c,a,b,z], x ∈ D) ∧ R a c ∧ R b c ∧ R c z := by
  classical
  obtain ⟨c,hc,hi,ho⟩ := degrees_on R ht D 2 1 (by omega)
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp hi
  obtain ⟨z,hz⟩ := card_pos.mp ho
  obtain ⟨aD,ac⟩ := mem_filter.mp ha
  obtain ⟨bD,bc⟩ := mem_filter.mp hb
  obtain ⟨zD,cz⟩ := mem_filter.mp hz
  have az : a ≠ z := fun eq => ((ht _ _).mp cz).2 (eq ▸ ac)
  have bz : b ≠ z := fun eq => ((ht _ _).mp cz).2 (eq ▸ bc)
  refine ⟨c,a,b,z,?_,?_,ac,bc,cz⟩
  · simp [List.nodup_cons,((ht _ _).mp ac).1.symm,((ht _ _).mp bc).1.symm,((ht _ _).mp cz).1,ab,az,bz]
  · intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption

private theorem low (R : V → V → Prop) (ht : Tournament R) (M : Finset V) (r : ℕ)
    (marks : r+4 ≤ M.card) (rich : ∀ x ∈ M, r+6 ≤ (LeafSlots.nb R x).card) :
    ∃ u ∈ M, Witness R r u := by
  classical
  obtain ⟨g,L,P,len,nd,chain,inside,cp,cand⟩ :=
    PathFan.path_fan (orient R false) (orient_law ht false) M r 2 (by decide) marks
  subst r
  obtain ⟨p,y,py,eqP,yp⟩ : ∃ p y, p ≠ y ∧ P = {p,y} ∧ R y p := by
    obtain ⟨i,j,ij,eq⟩ := card_eq_two.mp cp
    by_cases h : R j i
    · exact ⟨i,j,ij,eq,h⟩
    · exact ⟨j,i,ij.symm,eq.trans (Finset.pair_comm i j),(ht _ _).mpr ⟨ij,h⟩⟩
  obtain ⟨pm,pout,pg⟩ := cand p (by simp [eqP])
  obtain ⟨_,yout,yg⟩ := cand y (by simp [eqP])
  let line : Fin (L.length+1) ↪ V := ⟨(g::L).get,List.nodup_iff_injective_get.mp nd⟩
  have onLine (i) : line i ∈ g::L := List.get_mem _ _ _
  let B := LeafSlots.nb R p
  let used := ((g::L) ++ [p,y]).toFinset
  let D := B \ used
  have count : 5 ≤ D.card := by
    have hb := rich _ pm
    have h := card_sdiff_add_card_inter B used
    have inc : B ∩ used ⊆ (g::L).toFinset := by
      intro x hx
      obtain ⟨xb,xu⟩ := mem_inter.mp hx
      have px : R p x := (mem_filter.mp xb).2
      change x ∈ ((g::L) ++ [p,y]).toFinset at xu
      rw [List.mem_toFinset,List.mem_append] at xu
      refine List.mem_toFinset.mpr (xu.elim id ?_)
      intro side
      simp only [List.mem_cons,List.not_mem_nil,or_false] at side
      rcases side with rfl | rfl
      · exact False.elim (((ht _ _).mp px).1 rfl)
      · exact False.elim (((ht _ _).mp yp).2 px)
    have le := card_le_card inc
    rw [List.toFinset_card_of_nodup nd,List.length_cons] at le
    change L.length+6 ≤ B.card at hb
    change 5 ≤ (B \ used).card; omega
  obtain ⟨c,a,b,z,nd4,inD,ac,bc,cz⟩ := star4 R ht D count
  have free {x : V} (hx : x ∈ [c,a,b,z]) : R p x ∧ x ∉ g::L ∧ x ≠ p ∧ x ≠ y := by
    obtain ⟨hB,hf⟩ := mem_sdiff.mp (inD _ hx)
    have hxB : R p x := (mem_filter.mp hB).2
    change x ∉ ((g::L) ++ [p,y]).toFinset at hf
    rw [List.mem_toFinset,List.mem_append,not_or] at hf
    exact ⟨hxB,hf.1,fun h => hf.2 (by simp [h]),fun h => hf.2 (by simp [h])⟩
  have six := (show [p,y].Nodup by simp [py]).append nd4 (by
    intro x hx hx4; have no := free hx4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl <;> simp at no)
  have perm : ([0,2,1,3,4,5] : List (Fin 6)).Nodup := by decide
  have nd6 : [p,c,y,a,b,z].Nodup := perm.map (List.nodup_iff_injective_get.mp six)
  let side : Fin 6 ↪ V := ⟨[p,c,y,a,b,z].get,List.nodup_iff_injective_get.mp nd6⟩
  refine ⟨_,inside _ (onLine (Fin.last L.length)),line,side,?_,rfl,?_,pg,(free (by simp : c ∈ [c,a,b,z])).1,yg,ac,bc,cz⟩
  · intro i j eq
    have sIn : side j ∈ [p,c,y,a,b,z] := List.get_mem _ _ _
    rw [← eq] at sIn
    have ix := onLine i
    have cannot {x : V} (h : x ∈ [c,a,b,z]) : line i ≠ x := fun ex => (free h).2.1 (ex ▸ ix)
    simp [cannot (by simp : c ∈ [c,a,b,z]),cannot (by simp : a ∈ [c,a,b,z]),
      cannot (by simp : b ∈ [c,a,b,z]),cannot (by simp : z ∈ [c,a,b,z]),
      show line i ≠ p from fun e => pout (e ▸ ix),show line i ≠ y from fun e => yout (e ▸ ix)] at sIn
  · intro i
    have ch : List.Chain' R (g::L) := chain
    exact (List.chain'_iff_get.mp ch) i.val (by simp)

/-- In the exceptional orientation with two arrows entering g, each added
spine vertex costs only one extra prescribed root position. Choosing p
below its partner y saves two vertices in the host cutoff of round 19. -/
theorem short_run (r : ℕ) : Guaranteed (Copy (stem (forkShape false) false r)) (r+4) (2*r+9) := by
  classical
  induction r with
  | zero =>
    intro U _ R ht M marks room
    exact labelled_fork false U R ht M marks (by simp; omega)
  | succ r ih =>
    intro U _ R ht M marks room
    let pred (x : U) := LeafSlots.nb (fun a b => R b a) x
    by_cases high : ∃ u ∈ M, r+4 ≤ (pred u).card
    · obtain ⟨u,um,many⟩ := high
      let D := (univ : Finset U).erase u
      let inc : {x // x ∈ pred u} ↪ {x // x ∈ D} :=
        ⟨fun x => ⟨x.val,mem_erase.mpr ⟨((ht _ _).mp (mem_filter.mp x.property).2).1,mem_univ _⟩⟩,
          fun _ _ h => Subtype.ext (congrArg (fun z : {x // x ∈ D} => z.val) h)⟩
      let rel (x y : {x // x ∈ D}) := R x.val y.val
      have law : Tournament rel := by
        intro x y; change R x.val y.val ↔ x ≠ y ∧ ¬ R y.val x.val
        rw [ht]; exact and_congr_left (fun _ => not_congr Subtype.ext_iff.symm)
      obtain ⟨t,htm,old⟩ := ih _ rel law (univ.map inc)
        (by simpa using many) (by simp [D,card_erase_of_mem]; omega)
      obtain ⟨x,_,eq⟩ := mem_map.mp htm
      let val : {x // x ∈ D} ↪ U := ⟨Subtype.val,Subtype.val_injective⟩
      exact ⟨u,um,witness_iff.mp (push val (fun z => (mem_erase.mp z.property).1)
        (by rw [← eq]; exact (mem_filter.mp x.property).2) (witness_iff.mpr old))⟩
    · obtain ⟨u,um,wit⟩ := low R ht M (r+1) marks (by
        intro x xm
        have small : (pred x).card < r+4 := Nat.lt_of_not_ge (fun h => high ⟨x,xm,h⟩)
        have part : (LeafSlots.nb R x)ᶜ = insert x (pred x) := by
          ext v; simp only [mem_compl,mem_insert,LeafSlots.nb,pred,mem_filter,mem_univ,true_and]
          by_cases eq : v=x
          · subst v; simp [show ¬ R x x from fun h => ((ht _ _).mp h).1 rfl]
          · simp [eq,ht v x]
        have no : x ∉ pred x := fun hx => ((ht x x).mp (mem_filter.mp hx).2).1 rfl
        have h := congrArg Finset.card part
        rw [card_compl,card_insert_of_not_mem no] at h
        omega)
      exact ⟨u,um,witness_iff.mp wit⟩

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy
