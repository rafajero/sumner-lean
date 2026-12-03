import Sumner_Turn

/-! Rooted oriented trees with explicit vertex labels for all bends.
The seven base labels and the disjoint-sum injection follow round 16. -/
namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels
open Graft Finset
variable {V : Type} [Fintype V]

structure Shape where
  Nodes : Type
  finite : Fintype Nodes
  root : Nodes
  arc : Nodes → Nodes → Prop

attribute [instance] Shape.finite

def Copy (A : Shape) : Pattern := fun U _ R w =>
  ∃ f : A.Nodes ↪ U, f A.root = w ∧ ∀ i j, A.arc i j → R (f i) (f j)

noncomputable def forkShape (d : Bool) : Shape :=
  ⟨Fin 7,inferInstance,0,fun i j => (i,j) ∈
    [(1,0),(1,2),(if d then (0,3) else (3,0)),(4,2),(5,2),(2,6)]⟩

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

noncomputable def combine {X Y Z : Type} (f : X ↪ Z) (g : Y ↪ Z)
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

private theorem base_copy {R : V → V → Prop} (ht : Tournament R) {d : Bool} {g : V}
    (cert : Fork d V R g) : Copy (forkShape d) V R g := by
  obtain ⟨f,root,pg,pc,gy,ac,bc,cw⟩ := core_labels ht cert
  refine ⟨f,root,?_⟩
  intro i j edge
  cases d <;>
    simp only [forkShape,Bool.false_eq_true,if_false,if_true,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at edge <;>
    rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    first | exact pg | exact pc | exact gy | exact ac | exact bc | exact cw

/-- The new root is inl false, the bend is inl true, and inr labels the old tree. -/
noncomputable def extend (d : Bool) (A : Shape) : Shape :=
  ⟨Bool ⊕ A.Nodes,inferInstance,.inl false,fun i j =>
    (∃ u v, i = .inr u ∧ j = .inr v ∧ A.arc u v) ∨
    orient (fun x y => (x = .inl false ∨ x = .inr A.root) ∧ y = .inl true) d i j⟩

private theorem extend_copy {A : Shape} {R : V → V → Prop} (ht : Tournament R) {w : V} {d : Bool}
    (cert : Pair d (Copy A) V R w) : Copy (extend d A) V R w := by
  obtain ⟨v,D,wv,sep,g,gv,f,root,arcs⟩ := cert
  have ne := ((orient_law ht d) _ _).mp wv |>.1
  let head : Bool ↪ V := ⟨fun b => if b then v else w,by
    intro b c e; cases b <;> cases c <;> simp_all⟩
  let inc : {x // x ∈ D} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let emb := combine head (f.trans inc) (by
    intro b i; cases b
    · exact (sep _ (f i).property).1.symm
    · exact (sep _ (f i).property).2.symm)
  refine ⟨emb,rfl,?_⟩
  intro i j edge
  rcases edge with ⟨u,z,rfl,rfl,uz⟩ | edge
  · exact arcs u z uz
  · have rg : (f A.root).val = g.val := congrArg Subtype.val root
    cases d with
    | true =>
      rcases edge with ⟨rfl | rfl,rfl⟩
      · exact wv
      · change R (f A.root).val v; rw [rg]; exact gv
    | false =>
      rcases edge with ⟨rfl | rfl,rfl⟩
      · exact wv
      · change R v (f A.root).val; rw [rg]; exact gv

noncomputable def shape (ds : List Bool) (d : Bool) : Shape :=
  List.rec (forkShape d) (fun s _ A => extend s A) ds

theorem shape_count (ds : List Bool) (d : Bool) :
    Fintype.card (shape ds d).Nodes = 2*ds.length+7 := by
  induction ds with
  | nil => simp [shape,forkShape]
  | cons s ds ih =>
    change Fintype.card (Bool ⊕ (shape ds d).Nodes) = _
    rw [Fintype.card_sum,Fintype.card_bool,ih,List.length_cons]; omega

theorem realize_turns (ds : List Bool) {R : V → V → Prop} (ht : Tournament R)
    {w : V} {d : Bool} (cert : Turns ds (Fork d) V R w) : Copy (shape ds d) V R w := by
  induction ds generalizing V with
  | nil => exact base_copy ht cert
  | cons s ds ih =>
    obtain ⟨v,D,wv,sep,g,gv,rest⟩ := cert
    apply extend_copy ht
    refine ⟨v,D,wv,sep,g,gv,ih ?_ rest⟩
    intro x y; change R x.val y.val ↔ x ≠ y ∧ ¬ R y.val x.val
    rw [ht]; exact and_congr_left (fun _ => not_congr Subtype.ext_iff.symm)

theorem labelled_pairs (ds : List Bool) (last d : Bool) :
    Guaranteed (Copy (shape (ds++[last]) d)) 2 ((if d then 11 else 13)+2*ds.length) := by
  intro U _ R ht M hm room
  obtain ⟨w,mw,cert⟩ := fork_pairs ds d last _ R ht M hm room
  refine ⟨w,mw,realize_turns (ds++[last]) ht ?_⟩
  have append (xs : List Bool) (F : Pattern) : Turns (xs++[last]) F = Turns xs (Pair last F) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (Pair x) ih
  rw [append]; exact cert

theorem labelled_fork (d : Bool) :
    Guaranteed (Copy (forkShape d)) (if d then 3 else 4) (if d then 9 else 8) := by
  intro U _ R ht M hm room
  obtain ⟨g,hg,copy⟩ := fork_guarantee d _ R ht M hm room
  exact ⟨g,hg,base_copy ht copy⟩

theorem labelled_reset {A : Shape} {m N : ℕ} (good : Guaranteed (Copy A) m N) (s : Bool) :
    Guaranteed (Copy (extend s A)) 2 (max (N+2) (3*m+1)) := by
  intro U _ R ht M hm room
  obtain ⟨w,hw,cert⟩ := reset good s _ R ht M hm room
  exact ⟨w,hw,extend_copy ht cert⟩

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels
