import Sumner_RunFamily

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive
open Finset Graft

/-- A copy of A with one additional endpoint v in the specified direction.
The embedding of A avoids v. -/
def Tip (d : Bool) (A : Shape) : Pattern := fun _ _ R v =>
  ∃ f : A.Nodes ↪ _, (∀ i, f i ≠ v) ∧ orient R d (f A.root) v ∧
    ∀ i j, A.arc i j → R (f i) (f j)

private theorem place {U : Type} [Fintype U] {A : Shape} {R : U → U → Prop} {d : Bool}
    {w v : U} (ne : w ≠ v) (wv : orient R d w v) (f : A.Nodes ↪ U)
    (avoidW : ∀ i, f i ≠ w) (avoidV : ∀ i, f i ≠ v) (gv : orient R d (f A.root) v)
    (arcs : ∀ i j, A.arc i j → R (f i) (f j)) : Copy (extend d A) U R w := by
  let head : Bool ↪ U := ⟨fun b => if b then v else w,by
    intro b c h; cases b <;> cases c <;> simp_all⟩
  let emb := combine head f (by intro b i; cases b <;> first | exact (avoidW i).symm | exact (avoidV i).symm)
  refine ⟨emb,rfl,?_⟩
  intro i j h
  rcases h with ⟨x,y,rfl,rfl,xy⟩ | h
  · exact arcs x y xy
  · cases d <;> rcases h with ⟨rfl|rfl,rfl⟩ <;> first | exact wv | exact gv

private theorem in_complement {F : Pattern} {m N : ℕ} (good : Guaranteed F m N)
    {U : Type} [Fintype U] [DecidableEq U] (R : U → U → Prop) (ht : Tournament R)
    (D P : Finset U) (incl : P ⊆ D) (marks : m ≤ P.card) (room : N ≤ D.card) :
    ∃ v : {x // x ∈ D}, v.val ∈ P ∧ F _ (fun x y : {x // x ∈ D} => R x.val y.val) v := by
  classical
  let inc : {x // x ∈ P} ↪ {x // x ∈ D} :=
    ⟨fun x => ⟨x.val,incl x.property⟩,fun _ _ h => Subtype.ext (congrArg (fun z : {x // x ∈ D} => z.val) h)⟩
  let rel (x y : {x // x ∈ D}) := R x.val y.val
  have law : Tournament rel := by
    intro x y; change R x.val y.val ↔ x ≠ y ∧ ¬ R y.val x.val
    rw [ht]; exact and_congr_left (fun _ => not_congr Subtype.ext_iff.symm)
  obtain ⟨v,hv,wit⟩ := good _ rel law (univ.map inc) (by simpa using marks) (by simpa using room)
  obtain ⟨j,_,eq⟩ := mem_map.mp hv
  exact ⟨v,eq ▸ j.property,wit⟩

/-- Choose which role the second mark plays according to its degree.
Separate mark and host budgets for the two available embeddings. -/
theorem two_marks {A : Shape} {d : Bool} {m q N K S : ℕ}
    (short : Guaranteed (Copy A) m N) (long : Guaranteed (Tip d A) q K)
    (smallRoom : N+2 ≤ S) (largeRoom : K+1 ≤ S) (degree : m+q+1 ≤ S) :
    Guaranteed (Copy (extend d A)) 2 S := by
  classical
  intro U _ R ht M marks room
  let H := orient R d
  have hH : Tournament H := orient_law ht d
  let out (x : U) := univ.filter (H x)
  by_cases high : ∃ w ∈ M, q ≤ (out w).card
  · obtain ⟨w,wm,many⟩ := high
    let D := (univ : Finset U).erase w
    obtain ⟨v,hv,f,sep,gv,arcs⟩ := in_complement long R ht D (out w)
      (fun x hx => mem_erase.mpr ⟨((hH _ _).mp (mem_filter.mp hx).2).1.symm,mem_univ _⟩)
      many (by simp [D,card_erase_of_mem]; omega)
    let inc : {x // x ∈ D} ↪ U := ⟨Subtype.val,Subtype.val_injective⟩
    have wv := (mem_filter.mp hv).2
    exact ⟨w,wm,place ((hH _ _).mp wv).1 wv (f.trans inc) (fun i => (mem_erase.mp (f i).property).1)
      (fun i eq => sep i (Subtype.ext eq)) (by cases d <;> exact gv) arcs⟩
  · obtain ⟨x,xm,y,ym,ne⟩ := one_lt_card.mp (show 1 < M.card by omega)
    obtain ⟨w,wm,v,vm,wv⟩ : ∃ w ∈ M, ∃ v ∈ M, H w v := by
      by_cases h : H x y
      · exact ⟨x,xm,y,ym,h⟩
      · exact ⟨y,ym,x,xm,(hH _ _).mpr ⟨ne.symm,h⟩⟩
    have diff := ((hH _ _).mp wv).1
    let I := univ.filter (fun x => H x v)
    have part : Iᶜ = insert v (out v) := by
      ext x; simp only [I,out,mem_compl,mem_insert,mem_filter,mem_univ,true_and]
      by_cases eq : x=v
      · subst x; simp [show ¬ H v v from fun h => ((hH _ _).mp h).1 rfl]
      · simp [eq,hH v x,Ne.symm eq]
    have hc := congrArg Finset.card part
    rw [card_compl,card_insert_of_not_mem (show v ∉ out v by
      intro h; exact ((hH _ _).mp (mem_filter.mp h).2).1 rfl)] at hc
    let D := ({w,v} : Finset U)ᶜ
    have allow (z : U) : z ∈ D ↔ z ≠ w ∧ z ≠ v := by simp [D,not_or]
    obtain ⟨g,hg,f,root,arcs⟩ := in_complement short R ht D (I.erase w)
      (by intro z hz; obtain ⟨zw,zi⟩ := mem_erase.mp hz
          exact (allow z).mpr ⟨zw,((hH _ _).mp (mem_filter.mp zi).2).1⟩)
      (by rw [card_erase_of_mem (show w ∈ I from mem_filter.mpr ⟨mem_univ _,wv⟩)]
          have := Nat.lt_of_not_ge (fun h => high ⟨v,vm,h⟩); omega)
      (by change N ≤ (({w,v} : Finset U)ᶜ).card; rw [card_compl,card_pair diff]; omega)
    let inc : {x // x ∈ D} ↪ U := ⟨Subtype.val,Subtype.val_injective⟩
    refine ⟨w,wm,place diff wv (f.trans inc) (fun i => ((allow _).mp (f i).property).1)
      (fun i => ((allow _).mp (f i).property).2) ?_ arcs⟩
    change H (f A.root).val v
    rw [root]; exact (mem_filter.mp (mem_erase.mp hg).2).2

/-- Forget the last position of a spine. Its preceding endpoint feeds the
forgotten position in direction !e. -/
theorem trim {U : Type} [Fintype U] {R : U → U → Prop} (A : Shape) (e : Bool) (r : ℕ) (u : U)
    (copy : Copy (stem A e (r+1)) U R u) : Tip (!e) (stem A e r) U R u := by
  obtain ⟨f,root,arc⟩ := copy
  subst u
  cases r with
  | zero =>
    let g : A.Nodes ↪ U := ⟨fun j => f (.inr j),fun _ _ h => Sum.inr.inj (f.injective h)⟩
    refine ⟨g,fun _ h => Sum.noConfusion (f.injective h),?_,fun i j h => arc _ _ (Or.inl ⟨i,j,rfl,rfl,h⟩)⟩
    cases e <;> exact arc _ _ (Or.inr (Or.inr ⟨rfl,rfl⟩))
  | succ k =>
    let lift := (Fin.castSuccEmb (n := k+1)).sumMap (Function.Embedding.refl A.Nodes)
    refine ⟨lift.trans f,?_,?_,?_⟩
    · intro j h; have eq := f.injective h
      cases j with
      | inl i =>
        have ie : i.castSucc = Fin.last (k+1) := Sum.inl.inj eq
        exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val ie)
      | inr i => exact Sum.noConfusion eq
    · cases e <;> exact arc _ _ (Or.inr (Or.inl ⟨Fin.last k,rfl,rfl⟩))
    · intro i j h
      rcases h with ⟨a,b,rfl,rfl,ab⟩ | ⟨x,h⟩ | h
      · exact arc _ _ (Or.inl ⟨a,b,rfl,rfl,ab⟩)
      · cases e <;> obtain ⟨rfl,rfl⟩ := h <;> exact arc _ _ (Or.inr (Or.inl ⟨x.castSucc,rfl,rfl⟩))
      · cases e <;> obtain ⟨rfl,rfl⟩ := h <;> exact arc _ _ (Or.inr (Or.inr ⟨rfl,rfl⟩))

theorem trimmed_guarantee {A : Shape} {e : Bool} {r q K : ℕ}
    (long : Guaranteed (Copy (stem A e (r+1))) q K) : Guaranteed (Tip (!e) (stem A e r)) q K := by
  intro U _ R ht M hm room
  obtain ⟨v,hv,cp⟩ := long U R ht M hm room
  exact ⟨v,hv,trim A e r v cp⟩

/-- Attach a run of r+1 equal edges and one edge pointing the other way.
The size inherited from the old pattern grows by only r+2. -/
theorem block {A : Shape} {m N : ℕ} (good : Guaranteed (Copy A) m N) (pos : 0 < m) (e : Bool) (r : ℕ) :
    Guaranteed (Copy (extend (!e) (stem A e r))) 2 (max (N+r+2) (2*r+4*m)) := by
  apply two_marks (rooted_stem good pos e r) (trimmed_guarantee (rooted_stem good pos e (r+1)))
  · omega
  · omega
  · cases r <;> simp [budget] <;> omega

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive
