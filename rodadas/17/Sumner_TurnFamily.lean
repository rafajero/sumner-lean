import Sumner_TurnLabels

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels
open Finset Graft

private def step {X : Type} (d : Bool) (from_ to_ i j : X) : Prop :=
  if d then i = from_ ∧ j = to_ else i = to_ ∧ j = from_

private theorem mapped {X V : Type} {R : V → V → Prop} {d : Bool} (f : X → V) {x y i j : X}
    (arc : orient R d (f x) (f y)) (given : step d x y i j) : R (f i) (f j) := by
  cases d <;> obtain ⟨rfl,rfl⟩ := given <;> exact arc

/-- A directed prefix ending at the old root. Zero adds no vertices. -/
noncomputable def stem (A : Shape) (d : Bool) (l : ℕ) : Shape :=
  Nat.rec A (fun k _ =>
    ⟨Fin (k+1) ⊕ A.Nodes,inferInstance,.inl (Fin.last k),fun i j =>
      (∃ u v, i = .inr u ∧ j = .inr v ∧ A.arc u v) ∨
      (∃ u : Fin k, step d (.inl u.succ) (.inl u.castSucc) i j) ∨
      step d (.inl 0) (.inr A.root) i j⟩) l

theorem stem_count (A : Shape) (d : Bool) (l : ℕ) :
    Fintype.card (stem A d l).Nodes = l+Fintype.card A.Nodes := by
  cases l <;> simp [stem]

noncomputable def budget (l m : ℕ) : ℕ := if l=0 then m else l-1+2*m

/-- Reserve the path entirely among the marks. Its remaining m successors
are still marked candidates when the old rooted pattern is embedded. -/
theorem rooted_stem {A : Shape} {m N : ℕ} (good : Guaranteed (Copy A) m N) (pos : 0 < m)
    (d : Bool) (l : ℕ) : Guaranteed (Copy (stem A d l)) (budget l m) (N+l) := by
  classical
  cases l with
  | zero => simpa [stem,budget] using good
  | succ k =>
    intro U _ R ht M hm space
    obtain ⟨v,L,P,len,nd,chain,inside,cp,marks⟩ := PathFan.path_fan (orient R d) (orient_law ht d)
      M k m pos (by simpa [budget] using hm)
    let D := (v::L).toFinsetᶜ
    have free (z : U) : z ∈ D ↔ z ∉ v::L := by simp [D]
    have size : N ≤ Fintype.card {x // x ∈ D} := by
      rw [Fintype.card_coe,show D = _ from rfl,card_compl,List.toFinset_card_of_nodup nd,List.length_cons,len]
      omega
    let inc : {x // x ∈ P} ↪ {x // x ∈ D} :=
      ⟨fun x => ⟨x.val,(free _).mpr (marks x x.property).2.1⟩,
       fun _ _ e => Subtype.ext (congrArg (fun z : {x // x ∈ D} => z.val) e)⟩
    let Q := univ.map inc
    have enough : m ≤ Q.card := by simp [Q,cp]
    let rel (x y : {x // x ∈ D}) := R x.val y.val
    have law : Tournament rel := by
      intro x y; change R x.val y.val ↔ x ≠ y ∧ ¬ R y.val x.val
      rw [ht]; exact and_congr_left (fun _ => not_congr Subtype.ext_iff.symm)
    obtain ⟨g,hg,f,root,edges⟩ := good _ rel law Q enough size
    obtain ⟨z,_,eq⟩ := mem_map.mp hg
    have vg : orient R d v g.val := by rw [← eq]; exact (marks z z.property).2.2
    subst k
    let line : Fin (L.length+1) ↪ U := ⟨(v::L).get,List.nodup_iff_injective_get.mp nd⟩
    have lineMem (i) : line i ∈ v::L := List.get_mem _ _ _
    let incl : {x // x ∈ D} ↪ U := ⟨Subtype.val,Subtype.val_injective⟩
    let emb := combine line (f.trans incl) (by
      intro i j e
      change line i = (f j).val at e
      exact (free _).mp (f j).property (e ▸ lineMem i))
    refine ⟨line (Fin.last L.length),inside _ (lineMem _),emb,rfl,?_⟩
    intro i j arc
    rcases arc with ⟨u,w,rfl,rfl,uw⟩ | ⟨u,e⟩ | e
    · exact edges u w uw
    · apply mapped emb _ e
      have ch : List.Chain' (fun x y => orient R d y x) (v::L) := chain
      exact (List.chain'_iff_get.mp ch) u.val (by simp)
    · apply mapped emb _ e
      change orient R d v (f A.root).val; rw [root]; exact vg

abbrev HubNodes (A : Shape) (a b : ℕ) := (Fin a ⊕ Fin b) ⊕ (Unit ⊕ A.Nodes)

def HubCopy {V : Type} (R : V → V → Prop) (s : Bool) (A : Shape) (a b : ℕ) : Prop :=
  ∃ f : HubNodes A a b ↪ V,
    (∀ i, orient R s (f (.inl (.inl i))) (f (.inr (.inl ())))) ∧
    (∀ i, orient R s (f (.inr (.inl ()))) (f (.inl (.inr i)))) ∧
    orient R s (f (.inr (.inl ()))) (f (.inr (.inr A.root))) ∧
    ∀ i j, A.arc i j → R (f (.inr (.inr i))) (f (.inr (.inr j)))

theorem hub {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (s : Bool)
    {A : Shape} {m N : ℕ} (good : Guaranteed (Copy A) m N) (a b : ℕ)
    (degree : (2*a-1)+(2*(b+m)-1) < Fintype.card V)
    (space : a+b+1+N ≤ Fintype.card V) : HubCopy R s A a b := by
  classical
  let H := orient R s
  have hh : Tournament H := orient_law ht s
  obtain ⟨h,hi,ho⟩ := score H hh a (b+m) degree
  obtain ⟨I,hI,ci⟩ := le_card_iff_exists_subset_card.mp hi
  obtain ⟨B,hB,cb⟩ := le_card_iff_exists_subset_card.mp ho
  obtain ⟨O,hO,co⟩ := le_card_iff_exists_subset_card.mp (show b ≤ B.card by omega)
  have inc {x} (hx : x ∈ I) : H x h := (mem_filter.mp (hI hx)).2
  have out {x} (hx : x ∈ B) : H h x := (mem_filter.mp (hB hx)).2
  have apart {x} (hx : x ∈ B) : x ∉ I := fun xi => ((hh _ _).mp (out hx)).2 (inc xi)
  let D := (insert h (I ∪ O))ᶜ
  have free (x : V) : x ∈ D ↔ x ≠ h ∧ x ∉ I ∧ x ∉ O := by simp [D,not_or]
  have size : N ≤ Fintype.card {x // x ∈ D} := by
    rw [Fintype.card_coe,show D = _ from rfl,card_compl]
    have := card_insert_le h (I ∪ O); have := card_union_le I O; omega
  let P := B \ O
  have cp : P.card = m := by simp [P,card_sdiff hO,cb,co]
  let incl : {x // x ∈ P} ↪ {x // x ∈ D} :=
    ⟨fun x => ⟨x.val,(free _).mpr (by
      obtain ⟨xb,xo⟩ := mem_sdiff.mp x.property
      exact ⟨((hh _ _).mp (out xb)).1.symm,apart xb,xo⟩)⟩,
     fun _ _ e => Subtype.ext (congrArg (fun z : {x // x ∈ D} => z.val) e)⟩
  let Q := univ.map incl
  let rel (x y : {x // x ∈ D}) := R x.val y.val
  have law : Tournament rel := by
    intro x y; change R x.val y.val ↔ x ≠ y ∧ ¬ R y.val x.val
    rw [ht]; exact and_congr_left (fun _ => not_congr Subtype.ext_iff.symm)
  obtain ⟨g,hg,f,root,arcs⟩ := good _ rel law Q (by simp [Q,cp]) size
  obtain ⟨z,_,eq⟩ := mem_map.mp hg
  have hg' : H h g.val := by rw [← eq]; exact out (mem_sdiff.mp z.property).1
  let val (S : Finset V) : {x // x ∈ S} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let ai := (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans ci)).symm
  let bo := (Fintype.equivFinOfCardEq ((Fintype.card_coe O).trans co)).symm
  let leaves := combine (ai.toEmbedding.trans (val I)) (bo.toEmbedding.trans (val O)) (by
    intro i j e; change (ai i).val = (bo j).val at e
    exact apart (hO (bo j).property) (e ▸ (ai i).property))
  let center : Unit ↪ V := ⟨fun _ => h,fun _ _ _ => Subsingleton.elim _ _⟩
  let body := combine center (f.trans (val D)) (fun _ j => ((free _).mp (f j).property).1.symm)
  let emb := combine leaves body (by
    intro i j
    rcases j with ⟨⟩ | j
    · cases i with
      | inl i => exact ((hh _ _).mp (inc (ai i).property)).1
      | inr i => exact ((hh _ _).mp (out (hO (bo i).property))).1.symm
    · have freej := (free _).mp (f j).property
      cases i with
      | inl i =>
        intro e; change (ai i).val = (f j).val at e
        exact freej.2.1 (e ▸ (ai i).property)
      | inr i =>
        intro e; change (bo i).val = (f j).val at e
        exact freej.2.2 (e ▸ (bo i).property))
  refine ⟨emb,fun i => inc (ai i).property,fun i => out (hO (bo i).property),?_,arcs⟩
  change H h (f A.root).val; rw [root]; exact hg'

noncomputable abbrev End (ds : List Bool) (last d t : Bool) (l : ℕ) := stem (shape (ds++[last]) d) t l
abbrev Family {V : Type} (R : V → V → Prop) (s t last d : Bool) (ds : List Bool) (a b l : ℕ) :=
  HubCopy R s (End ds last d t l) a b

noncomputable def order (a b l : ℕ) (ds : List Bool) := a+b+l+2*ds.length+10

theorem vertex_count (ds : List Bool) (last d t : Bool) (a b l : ℕ) :
    Fintype.card (HubNodes (End ds last d t l) a b) = order a b l ds := by
  simp [HubNodes,End,stem_count,shape_count,order]; omega

theorem family_bound {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (s t last d : Bool) (ds : List Bool) (a b l : ℕ)
    (room : order a b l ds + (if d then 2 else 4) ≤ Fintype.card V)
    (scoreBound : (2*a-1)+(2*(b+budget l 2)-1) < Fintype.card V) :
    Family R s t last d ds a b l := by
  apply hub R ht s (rooted_stem (labelled_pairs ds last d) (by decide) t l) a b scoreBound
  unfold order at room; cases d <;> simp_all <;> omega

theorem sumner_family {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (s t last d : Bool) (ds : List Bool) (a b l : ℕ)
    (room : 2*order a b l ds-2 ≤ Fintype.card V) : Family R s t last d ds a b l := by
  apply family_bound R ht
  · unfold order at *; cases d <;> simp_all <;> omega
  · unfold order at room; unfold budget; split <;> omega

/-- Five incoming leaves, two directed prefix vertices, two bends, 19 tree vertices. -/
theorem nineteen_in_twenty_one {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (room : 21 ≤ Fintype.card V) : Family R true true true true [false] 5 0 2 := by
  apply family_bound R ht
  · simpa [order] using room
  · simp [budget]; omega

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels
