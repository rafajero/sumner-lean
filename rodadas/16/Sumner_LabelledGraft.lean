import Sumner_Graft

/-! Concrete vertex labels and an injective edge-preserving map for the family.
Core labels 0,...,6 are g,p,c,y,a,b,w in that order. Link labels run from
the tip at 0 to the hub end at k. -/
namespace SumnerLocal.MixedBrooms.Attachment.Graft.Labelled
open Finset
variable {V : Type} [Fintype V]

abbrev Vertex (a b k : ℕ) := (Fin a ⊕ Fin b) ⊕ (Fin (k+1) ⊕ (Unit ⊕ Fin 7))
noncomputable abbrev leafI {a b k} (i : Fin a) : Vertex a b k := .inl (.inl i)
noncomputable abbrev leafO {a b k} (i : Fin b) : Vertex a b k := .inl (.inr i)
noncomputable abbrev link {a b k} (i : Fin (k+1)) : Vertex a b k := .inr (.inl i)
noncomputable abbrev hub {a b k} : Vertex a b k := .inr (.inr (.inl ()))
noncomputable abbrev core {a b k} (i : Fin 7) : Vertex a b k := .inr (.inr (.inr i))

theorem vertex_count (a b k : ℕ) : Fintype.card (Vertex a b k) = a+b+k+9 := by
  simp [Vertex]; omega

/-- These are all the requested arcs. Additional host arcs are allowed. -/
def Embeds (R : V → V → Prop) (hubForward pathForward d : Bool) (a b k : ℕ) : Prop :=
  ∃ f : Vertex a b k ↪ V,
    (∀ i, orient R hubForward (f (leafI i)) (f hub)) ∧
    (∀ i, orient R hubForward (f hub) (f (leafO i))) ∧
    orient R hubForward (f hub) (f (link (Fin.last k))) ∧
    (∀ j : Fin k, orient R pathForward (f (link j.succ)) (f (link j.castSucc))) ∧
    orient R pathForward (f (link 0)) (f (core 0)) ∧
    R (f (core 1)) (f (core 0)) ∧ R (f (core 1)) (f (core 2)) ∧
    orient R d (f (core 0)) (f (core 3)) ∧ R (f (core 4)) (f (core 2)) ∧
    R (f (core 5)) (f (core 2)) ∧ R (f (core 2)) (f (core 6))

private theorem core_labels {R : V → V → Prop} (ht : Tournament R) {g : V} {d : Bool}
    (copy : Fork d V R g) :
    ∃ f : Fin 7 ↪ V, f 0 = g ∧ R (f 1) (f 0) ∧ R (f 1) (f 2) ∧
      orient R d (f 0) (f 3) ∧ R (f 4) (f 2) ∧ R (f 5) (f 2) ∧ R (f 2) (f 6) := by
  classical
  obtain ⟨I,O,ci,co,_,hin,hout,p,c,A,B,dp,dc,dg,cg,pc,pg,ca,cb,inc,out⟩ := copy
  obtain ⟨y,belongs,gy⟩ : ∃ y, (y ∈ I ∨ y ∈ O) ∧ orient R d g y := by
    cases d with
    | false =>
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < I.card by simpa using ci.ge)
      exact ⟨y,Or.inl hy,hin _ hy⟩
    | true =>
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < O.card by simpa using co.ge)
      exact ⟨y,Or.inr hy,hout _ hy⟩
  have avoid {z : V} (ok : z ∉ I ∧ z ∉ O) : z ≠ y := by
    rintro rfl; exact belongs.elim ok.1 ok.2
  obtain ⟨a,b,ab,eqA⟩ := card_eq_two.mp ca
  obtain ⟨w,eqB⟩ := card_eq_one.mp cb
  have ha : a ∈ A := by simp [eqA]
  have hb : b ∈ A := by simp [eqA]
  have hw : w ∈ B := by simp [eqB]
  obtain ⟨_,apart,exts⟩ := MixedCentre.distinct_roles ht pc pg cg
    (fun z hz => (inc z hz).2) (fun z hz => (out z hz).2)
  have ew := exts w (mem_union_right _ hw)
  have ea := exts a (mem_union_left _ ha)
  have eb := exts b (mem_union_left _ hb)
  have aw : a ≠ w := fun e => disjoint_left.mp apart ha (e ▸ hw)
  have bw : b ≠ w := fun e => disjoint_left.mp apart hb (e ▸ hw)
  let l := [g,p,c,y,a,b,w]
  have nd : l.Nodup := by
    simp only [l,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
      not_false_eq_true,not_or,and_true]
    exact ⟨⟨((ht _ _).mp pg).1.symm,cg.symm,avoid dg,ea.2.2.symm,eb.2.2.symm,ew.2.2.symm⟩,
      ⟨((ht _ _).mp pc).1,avoid dp,ea.1.symm,eb.1.symm,ew.1.symm⟩,
      ⟨avoid dc,ea.2.1.symm,eb.2.1.symm,ew.2.1.symm⟩,
      ⟨(avoid (inc a ha).1).symm,(avoid (inc b hb).1).symm,(avoid (out w hw).1).symm⟩,
      ⟨ab,aw⟩,bw⟩
  exact ⟨⟨l.get,List.nodup_iff_injective_get.mp nd⟩,rfl,pg,pc,gy,
    (inc a ha).2.2.2,(inc b hb).2.2.2,(out w hw).2.2⟩

private noncomputable def combine {X Y Z : Type} (f : X ↪ Z) (g : Y ↪ Z)
    (disj : ∀ i j, f i ≠ g j) : X ⊕ Y ↪ Z :=
  ⟨Sum.elim f g,by
    intro i j eq
    cases i with
    | inl i => cases j with
      | inl j => exact congrArg Sum.inl (f.injective eq)
      | inr j => exact False.elim (disj _ _ eq)
    | inr i => cases j with
      | inl j => exact False.elim (disj _ _ eq.symm)
      | inr j => exact congrArg Sum.inr (g.injective eq)⟩

theorem realize {R : V → V → Prop} (ht : Tournament R) {s t d : Bool} {a b k : ℕ}
    (family : Family R s t d a b k) : Embeds R s t d a b k := by
  classical
  obtain ⟨h,v,L,I,O,D,ci,co,io,hi,ho,inc,out,len,nd,chain,path,free,g,vg,copy⟩ := family
  let rel (x y : {z // z ∈ D}) := R x.val y.val
  have law : Tournament rel := by
    intro x y; change R x.val y.val ↔ x ≠ y ∧ ¬ R y.val x.val
    rw [ht]; exact and_congr_left (fun _ => not_congr Subtype.ext_iff.symm)
  obtain ⟨u,ug,pg,pc,gy,ac,bc,cw⟩ := core_labels law copy
  let incl (S : Finset V) : {z // z ∈ S} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let aI := (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans ci)).symm
  let bO := (Fintype.equivFinOfCardEq ((Fintype.card_coe O).trans co)).symm
  let iMap := aI.toEmbedding.trans (incl I)
  let oMap := bO.toEmbedding.trans (incl O)
  let leafMap := combine iMap oMap (by
    intro i j eq
    change (aI i).val = (bO j).val at eq
    exact disjoint_left.mp io (aI i).property (eq ▸ (bO j).property))
  let center : Unit ↪ V := ⟨fun _ => h,fun _ _ _ => Subsingleton.elim _ _⟩
  let body := u.trans (incl D)
  let endMap := combine center body (fun _ j eq => (free _ (u j).property).1 eq.symm)
  subst k
  let line : Fin (L.length+1) ↪ V := ⟨(v::L).get,List.nodup_iff_injective_get.mp nd⟩
  have lineMem (j) : line j ∈ v::L := List.get_mem _ _ _
  let rest := combine line endMap (by
    intro i j; cases j with
    | inl z => exact (path _ (lineMem i)).1
    | inr z =>
      intro eq; change line i = (u z).val at eq
      exact (free _ (u z).property).2.2.2 (eq ▸ lineMem i))
  let f := combine leafMap rest (by
    intro i j
    have noI : rest j ∉ I := by
      rcases j with x | x
      · exact (path _ (lineMem x)).2.1
      · rcases x with _ | x
        · exact hi
        · exact (free _ (u x).property).2.1
    have noO : rest j ∉ O := by
      rcases j with x | x
      · exact (path _ (lineMem x)).2.2.1
      · rcases x with _ | x
        · exact ho
        · exact (free _ (u x).property).2.2.1
    cases i with
    | inl i => exact fun eq => noI (eq ▸ (aI i).property)
    | inr i => exact fun eq => noO (eq ▸ (bO i).property))
  refine ⟨f,fun i => inc _ (aI i).property,fun i => out _ (bO i).property,
    (path _ (lineMem _)).2.2.2,?_,?_,pg,pc,?_,ac,bc,cw⟩
  · intro j
    have ch : List.Chain' (fun x y => orient R t y x) (v::L) := chain
    exact (List.chain'_iff_get.mp ch) j.val (by simp)
  · change orient R t v (u 0).val; rw [ug]; exact vg
  · cases d <;> exact gy

theorem embeds_sumner (R : V → V → Prop) (ht : Tournament R) (s t d : Bool) (a b k : ℕ)
    (size : 2*Fintype.card (Vertex a b k)-2 ≤ Fintype.card V) : Embeds R s t d a b k := by
  rw [vertex_count] at size
  exact realize ht (sumner_family R ht s t d a b k size)

theorem embeds_outward (R : V → V → Prop) (ht : Tournament R) (s t : Bool) (a b k : ℕ)
    (size : 2*Fintype.card (Vertex a b k)-6 ≤ Fintype.card V) : Embeds R s t true a b k := by
  rw [vertex_count] at size
  exact realize ht (outward_saving R ht s t a b k size)

theorem embeds_opposite_leaf (R : V → V → Prop) (ht : Tournament R) (s t d : Bool) (a b k : ℕ)
    (ha : 0 < a)
    (size : 2*Fintype.card (Vertex a b k)-(if d then 7 else 3) ≤ Fintype.card V) :
    Embeds R s t d a b k := by
  rw [vertex_count] at size
  exact realize ht (opposite_leaf_saving R ht s t d a b k ha size)

/-- A 15-vertex example with six internal vertices in every tournament of order at least 23. -/
theorem fifteen_in_twenty_three (R : V → V → Prop) (ht : Tournament R)
    (size : 23 ≤ Fintype.card V) : Embeds R true true true 5 0 1 := by
  apply embeds_opposite_leaf R ht _ _ _ _ _ _ (by decide)
  rw [vertex_count]
  exact size

end SumnerLocal.MixedBrooms.Attachment.Graft.Labelled
