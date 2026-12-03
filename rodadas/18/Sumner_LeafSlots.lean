import Sumner_InteriorTurn

/-! Marked positions for a single new vertex attached to the seven-vertex fork. -/
namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.LeafSlots
open Finset Graft
variable {V : Type} [Fintype V]

noncomputable def nb (R : V → V → Prop) (v : V) : Finset V := by
  classical exact univ.filter (R v)

private theorem mem_nb {R : V → V → Prop} {v x : V} : x ∈ nb R v ↔ R v x := by
  classical simp [nb]

private theorem loopless {R : V → V → Prop} (ht : Tournament R) (x : V) : ¬ R x x :=
  fun e => ((ht _ _).mp e).1 rfl

private theorem opposite_room (T : V → V → Prop) (ht : Tournament T) (x : V) :
    (nb T x).card + (nb (fun a b => T b a) x).card + 1 = Fintype.card V := by
  classical
  have part : (nb T x)ᶜ = insert x (nb (fun a b => T b a) x) := by
    ext v; simp only [mem_compl,mem_insert,mem_nb]
    by_cases eq : v=x
    · subst v; simp [loopless ht]
    · simp [eq,ht v x]
  have hc := congrArg Finset.card part
  have fresh : x ∉ nb (fun a b => T b a) x := fun h => loopless ht x ((mem_nb (R := fun a b => T b a)).mp h)
  rw [card_compl,card_insert_of_not_mem fresh] at hc
  have := card_le_univ (nb T x); omega

private theorem choose_pair (R : V → V → Prop) (ht : Tournament R) (M : Finset V)
    (hm : 2 ≤ M.card) : ∃ u ∈ M, ∃ g ∈ M, R u g := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < M.card by omega)
  by_cases xy : R x y
  · exact ⟨x,hx,y,hy,xy⟩
  · exact ⟨y,hy,x,hx,(ht _ _).mpr ⟨ne.symm,xy⟩⟩

/-- The slots are distinct; every chosen incoming neighbour differs from
the centre and from its chosen outgoing neighbour. -/
private theorem choose_star (R : V → V → Prop) (ht : Tournament R) (S : Finset V) (i : ℕ)
    (size : (2*i-1)+1 < S.card) :
    ∃ c ∈ S, ∃ z ∈ S, R c z ∧ ∃ f : Fin i ↪ V,
      ∀ j, f j ∈ S ∧ R (f j) c ∧ f j ≠ z := by
  classical
  obtain ⟨c,cs,many,one⟩ := degrees_on R ht S i 1 (by omega)
  obtain ⟨z,hz⟩ := card_pos.mp one
  obtain ⟨zs,cz⟩ := mem_filter.mp hz
  obtain ⟨I,sub,ci⟩ := le_card_iff_exists_subset_card.mp many
  let a := (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans ci)).symm
  let emb : Fin i ↪ V := a.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨c,cs,z,zs,cz,emb,?_⟩
  intro j; obtain ⟨js,jc⟩ := mem_filter.mp (sub (a j).property)
  exact ⟨js,jc,fun eq => ((ht _ _).mp cz).2 (eq ▸ jc)⟩

private theorem fresh_room (S F : Finset V) [DecidableEq V] : S.card ≤ (S \ F).card + F.card := by
  have h := card_sdiff_add_card_inter S F
  have := card_le_card (inter_subset_right S F); omega

private theorem attach_one {A : Shape} {R : V → V → Prop} (e : Bool) (u : V) (f : A.Nodes ↪ V)
    (fresh : ∀ i, u ≠ f i) (edge : orient R e u (f A.root))
    (arcs : ∀ i j, A.arc i j → R (f i) (f j)) : Copy (stem A e 1) V R u := by
  let hd : Fin 1 ↪ V := ⟨fun _ => u,fun _ _ _ => Subsingleton.elim _ _⟩
  let emb := combine hd f (fun _ j => fresh j)
  refine ⟨emb,rfl,?_⟩
  intro i j h
  rcases h with ⟨x,y,rfl,rfl,xy⟩ | ⟨x,_⟩ | h
  · exact arcs x y xy
  · exact Fin.elim0 x
  · cases e <;> obtain ⟨rfl,rfl⟩ := h <;> exact edge

private theorem high {A : Shape} {m N : ℕ} (good : Guaranteed (Copy A) m N)
    (R : V → V → Prop) (ht : Tournament R) (e : Bool) (u : V)
    (many : m ≤ (nb (orient R e) u).card) (size : N+1 ≤ Fintype.card V) :
    Copy (stem A e 1) V R u := by
  classical
  let D := (univ : Finset V).erase u
  let P := nb (orient R e) u
  let inc : {x // x ∈ P} ↪ {x // x ∈ D} :=
    ⟨fun x => ⟨x.val,mem_erase.mpr ⟨(((orient_law ht e) _ _).mp (mem_nb.mp x.property)).1.symm,mem_univ _⟩⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : {x // x ∈ D} => z.val) h)⟩
  let rel (x y : {x // x ∈ D}) := R x.val y.val
  have law : Tournament rel := by
    intro x y; change R x.val y.val ↔ x ≠ y ∧ ¬ R y.val x.val
    rw [ht]; exact and_congr_left (fun _ => not_congr Subtype.ext_iff.symm)
  obtain ⟨g,hg,f,root,arcs⟩ := good _ rel law (univ.map inc)
    (by simpa [P] using many) (by simp [D,card_erase_of_mem]; omega)
  obtain ⟨x,_,eq⟩ := mem_map.mp hg
  let emb := f.trans (⟨Subtype.val,Subtype.val_injective⟩ : {x // x ∈ D} ↪ V)
  apply attach_one e u emb (fun j => (mem_erase.mp (f j).property).1.symm) _ arcs
  change orient R e u (f A.root).val
  rw [root,← eq]; exact mem_nb.mp x.property

noncomputable def needed (e d : Bool) : ℕ := if e then (if d then 3 else 2) else (if d then 3 else 5)

def Raw (R : V → V → Prop) (e d : Bool) (u : V) : Prop :=
  ∃ g p c y a b z : V, [u,g,p,c,y,a,b,z].Nodup ∧ orient R e u g ∧
    R p g ∧ R p c ∧ orient R d g y ∧ R a c ∧ R b c ∧ R c z

theorem raw_iff {R : V → V → Prop} {e d : Bool} {u : V} :
    Raw R e d u ↔ Copy (stem (forkShape d) e 1) V R u := by
  constructor
  · rintro ⟨g,p,c,y,a,b,z,nd,ug,pg,pc,gy,ac,bc,cz⟩
    obtain ⟨apart,rest⟩ := List.nodup_cons.mp nd
    let f : Fin 7 ↪ V := ⟨[g,p,c,y,a,b,z].get,List.nodup_iff_injective_get.mp rest⟩
    apply attach_one e u (A := forkShape d) f (fun i eq => apart (eq ▸ List.get_mem _ _ _)) ug
    intro i j edge
    cases d <;>
      simp only [forkShape,Bool.false_eq_true,if_false,if_true,List.mem_cons,List.not_mem_nil,
        or_false,Prod.mk.injEq] at edge <;>
      rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      first | exact pg | exact pc | exact gy | exact ac | exact bc | exact cz
  · rintro ⟨f,root,arcs⟩
    subst u
    let v (i : Fin 7) := f (.inr i)
    have old (i j : Fin 7) (h : (forkShape d).arc i j) : R (v i) (v j) :=
      arcs _ _ (Or.inl ⟨i,j,rfl,rfl,h⟩)
    have nd : ([.inl 0,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6] :
      List (Fin 1 ⊕ Fin 7)).Nodup := by decide
    refine ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,nd.map f.injective,?_,old 1 0 ?_,old 1 2 ?_,?_,
      old 4 2 ?_,old 5 2 ?_,old 2 6 ?_⟩
    · cases e <;> exact arcs _ _ (Or.inr (Or.inr ⟨rfl,rfl⟩))
    · cases d <;> simp [forkShape]
    · cases d <;> simp [forkShape]
    · cases d
      · exact old 3 0 (by simp [forkShape])
      · exact old 0 3 (by simp [forkShape])
    all_goals cases d <;> simp [forkShape]

private theorem avoid (S : Finset V) (L : List V) (k : ℕ) (h : L.length+k ≤ S.card) :
    ∃ D : Finset V, k ≤ D.card ∧ ∀ x ∈ D, x ∈ S ∧ x ∉ L := by
  classical
  refine ⟨S \ L.toFinset,?_,?_⟩
  · have := fresh_room S L.toFinset
    have := List.toFinset_card_le L
    omega
  · intro x hx; simpa using mem_sdiff.mp hx

private theorem path3 {R : V → V → Prop} (ht : Tournament R) {M : Finset V} (size : 3 ≤ M.card) :
    ∃ x ∈ M, ∃ g ∈ M, ∃ y ∈ M, [x,g,y].Nodup ∧ R x g ∧ R g y := by
  obtain ⟨g,gm,y,ym,gy,f,h⟩ := choose_star R ht M 1 (by omega)
  obtain ⟨xm,xg,xy⟩ := h 0
  exact ⟨_,xm,g,gm,y,ym,by simp [List.nodup_cons,((ht _ _).mp xg).1,xy,((ht _ _).mp gy).1],xg,gy⟩

private theorem build_left {R : V → V → Prop} (ht : Tournament R) {u g p y : V} {d : Bool}
    (base : [u,g,p,y].Nodup) (pg : R p g) (gu : R g u) (gy : orient R d g y)
    (rich : 10 ≤ (nb R p).card) : Raw R false d u := by
  obtain ⟨D,sz,free⟩ := avoid (nb R p) [u,g,p,y] 5 (by simpa using (show 4+5 ≤ _ by omega))
  obtain ⟨c,cs,z,zs,cz,f,h⟩ := choose_star R ht D 2 (by omega)
  obtain ⟨as_,ac,az⟩ := h 0
  obtain ⟨bs,bc,bz⟩ := h 1
  have ab : f 0 ≠ f 1 := fun eq => (by decide : (0 : Fin 2) ≠ 1) (f.injective eq)
  have slot : [c,f 0,f 1,z].Nodup := by
    simp [List.nodup_cons,((ht _ _).mp ac).1.symm,((ht _ _).mp bc).1.symm,((ht _ _).mp cz).1,ab,az,bz]
  have allin : ∀ x ∈ [c,f 0,f 1,z], x ∈ D := by
    intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have total := base.append slot (fun _ left right => (free _ (allin _ right)).2 left)
  have perm : ([0,1,2,4,3,5,6,7] : List (Fin 8)).Nodup := by decide
  exact ⟨g,p,c,y,_,_,z,perm.map (List.nodup_iff_injective_get.mp total),gu,pg,
    mem_nb.mp (free _ cs).1,gy,ac,bc,cz⟩

private theorem build_right {R : V → V → Prop} (ht : Tournament R) {u g y : V} {d : Bool}
    (base : [u,g,y].Nodup) (ug : R u g) (gy : orient R d g y)
    (rich : 10 ≤ (nb (fun a b => R b a) g).card) : Raw R true d u := by
  obtain ⟨D,sz,free⟩ := avoid (nb (fun a b => R b a) g) [u,g,y] 7 (by simpa using rich)
  obtain ⟨c,cs,z,zs,cz,f,h⟩ := choose_star R ht D 3 (by omega)
  obtain ⟨ps,pc,pz⟩ := h 0
  obtain ⟨as_,ac,az⟩ := h 1
  obtain ⟨bs,bc,bz⟩ := h 2
  have diff (i j : Fin 3) (ne : i ≠ j) : f i ≠ f j := fun eq => ne (f.injective eq)
  have slot : [f 0,c,f 1,f 2,z].Nodup := by
    simp [List.nodup_cons,((ht _ _).mp pc).1,((ht _ _).mp ac).1.symm,((ht _ _).mp bc).1.symm,
      ((ht _ _).mp cz).1,diff 0 1 (by decide),diff 0 2 (by decide),diff 1 2 (by decide),pz,az,bz]
  have allin : ∀ x ∈ [f 0,c,f 1,f 2,z], x ∈ D := by
    intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption
  have total := base.append slot (fun _ left right => (free _ (allin _ right)).2 left)
  have perm : ([0,1,3,4,2,5,6,7] : List (Fin 8)).Nodup := by decide
  exact ⟨g,_,c,y,_,_,z,perm.map (List.nodup_iff_injective_get.mp total),ug,
    (mem_nb (R := fun a b => R b a)).mp (free _ ps).1,pc,gy,ac,bc,cz⟩

/-- The four marked-root bounds, valid for every host of order at least 14. -/
theorem upper (e d : Bool) : Guaranteed (Copy (stem (forkShape d) e 1)) (needed e d) 14 := by
  classical
  intro U _ R ht M hm room
  by_cases large : ∃ u ∈ M, (if d then 3 else 4) ≤ (nb (orient R e) u).card
  · obtain ⟨u,um,many⟩ := large
    exact ⟨u,um,high (labelled_fork d) R ht e u many (by cases d <;> simp <;> omega)⟩
  have rich (x : U) (xm : x ∈ M) : 10 ≤ (nb (fun a b => orient R e b a) x).card := by
    have h := opposite_room (orient R e) (orient_law ht e) x
    have notLarge : ¬ (if d then 3 else 4) ≤ (nb (orient R e) x).card := fun h => large ⟨x,xm,h⟩
    cases d <;> simp only [Bool.false_eq_true,if_false,if_true] at notLarge <;> omega
  cases e <;> cases d <;> simp only [needed,Bool.false_eq_true,if_false,if_true] at hm
  · obtain ⟨g,_,u,um,gu,f,h⟩ := choose_star R ht M 2 (by omega)
    obtain ⟨pm,pg,pu⟩ := h 0
    obtain ⟨_,yg,yu⟩ := h 1
    have py : f 0 ≠ f 1 := fun eq => (by decide : (0 : Fin 2) ≠ 1) (f.injective eq)
    refine ⟨u,um,raw_iff.mp (build_left ht ?_ pg gu (d := false) yg (rich _ pm))⟩
    simp [List.nodup_cons,((ht _ _).mp gu).1.symm,pu.symm,yu.symm,((ht _ _).mp pg).1.symm,
      ((ht _ _).mp yg).1.symm,py]
  · obtain ⟨p,pm,g,gm,u,um,nd,pg,gu⟩ := path3 ht hm
    obtain ⟨D,sz,free⟩ := avoid (nb R g) [u,g,p] 1 (by have := rich _ gm; change 10 ≤ (nb R g).card at this; simpa using (show 3+1 ≤ _ by omega))
    obtain ⟨y,ys⟩ := card_pos.mp sz
    obtain ⟨gy,apart⟩ := free _ ys
    have ugp : [u,g,p].Nodup := by
      have perm : ([2,1,0] : List (Fin 3)).Nodup := by decide
      exact perm.map (List.nodup_iff_injective_get.mp nd)
    have allfour : ([u,g,p] ++ [y]).Nodup := ugp.append (by simp)
      (by intro x hx hy; simp only [List.mem_singleton] at hy; exact apart (hy ▸ hx))
    exact ⟨u,um,raw_iff.mp (build_left ht allfour pg gu (d := true) (mem_nb.mp gy) (rich _ pm))⟩
  · obtain ⟨u,um,g,gm,ug⟩ := choose_pair R ht M hm
    obtain ⟨D,sz,free⟩ := avoid (nb (fun a b => R b a) g) [u,g] 1
      (by have := rich _ gm; change 10 ≤ (nb (fun a b => R b a) g).card at this; simpa using (show 2+1 ≤ _ by omega))
    obtain ⟨y,ys⟩ := card_pos.mp sz
    obtain ⟨yg,apart⟩ := free _ ys
    have pair : [u,g].Nodup := by simp [((ht _ _).mp ug).1]
    have three : ([u,g] ++ [y]).Nodup := pair.append (by simp)
      (by intro x hx hy; simp only [List.mem_singleton] at hy; exact apart (hy ▸ hx))
    exact ⟨u,um,raw_iff.mp (build_right ht three ug (d := false) ((mem_nb (R := fun a b => R b a)).mp yg) (rich _ gm))⟩
  · obtain ⟨u,um,g,gm,y,_,nd,ug,gy⟩ := path3 ht hm
    exact ⟨u,um,raw_iff.mp (build_right ht nd ug (d := true) gy (rich _ gm))⟩

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.LeafSlots
