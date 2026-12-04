import Sumner_OrderedTrees

namespace SumnerLocal.ThreeArmBounds
open Finset
open scoped Classical
attribute [local simp] Sum.inl.injEq Sum.inr.injEq
namespace Plan

noncomputable def point : Plan where
  Node := Unit
  finite := inferInstance
  root := ()
  parent := id
  root_parent := rfl
  serial := ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩
  first := rfl
  prior := fun _ h => False.elim (h (Subsingleton.elim _ _))
  kids := fun _ => []
  nodup := fun _ => List.nodup_nil
  mem := fun x y => by cases x; cases y; simp [Greedy.Child]

noncomputable def graft (A B : Plan) : Plan := by
  classical
  let t (z : A.Node ⊕ B.Node) := z.elim A.serial (fun y => univ.sup A.serial + 1 + B.serial y)
  have upper (x : A.Node) : A.serial x ≤ univ.sup A.serial := le_sup (f:=A.serial) (mem_univ _)
  let p : (A.Node ⊕ B.Node) → (A.Node ⊕ B.Node) := Sum.elim (fun x => Sum.inl (A.parent x))
    (fun y => if y=B.root then Sum.inl A.root else Sum.inr (B.parent y))
  let kids : (A.Node ⊕ B.Node) → List (A.Node ⊕ B.Node) := Sum.elim
    (fun x => (A.kids x).map Sum.inl ++ (if x=A.root then [Sum.inr B.root] else []))
    (fun y => (B.kids y).map Sum.inr)
  refine ⟨A.Node ⊕ B.Node,(inferInstanceAs (Fintype (A.Node ⊕ B.Node))),Sum.inl A.root,p,congrArg Sum.inl A.root_parent,⟨t,?_⟩,
    A.first,?_,kids,?_,?_⟩
  · intro u v eq
    cases u with
    | inl x =>
      cases v with
      | inl y => exact congrArg Sum.inl (A.serial.injective eq)
      | inr y =>
        change A.serial x = _+1+B.serial y at eq; have := upper x; omega
    | inr x =>
      cases v with
      | inl y =>
        change _+1+B.serial x = A.serial y at eq; have := upper y; omega
      | inr y => exact congrArg Sum.inr (B.serial.injective (Nat.add_left_cancel eq))
  · rintro (x|y) ne
    · exact A.prior x (fun h => ne (congrArg Sum.inl h))
    · by_cases br : y=B.root
      · change t (if y=B.root then _ else _) < _; rw [if_pos br]
        change A.serial A.root < _+1+B.serial y; have := upper A.root; omega
      · change t (if y=B.root then _ else _) < _; rw [if_neg br]
        exact Nat.add_lt_add_left (B.prior y br) _
  · rintro (x|y)
    · by_cases rt : x=A.root
      · simp only [kids,Sum.elim_inl,if_pos rt,List.nodup_append]
        exact ⟨(A.nodup x).map Sum.inl_injective,by simp,by simp [List.disjoint_left]⟩
      · simpa [kids,rt] using (A.nodup x).map (@Sum.inl_injective _ B.Node)
    · exact (B.nodup y).map Sum.inr_injective
  · rintro (x|x) (y|y)
    · by_cases rt : x=A.root <;> simpa [kids,p,rt,Greedy.Child] using A.mem x y
    · by_cases rt : x=A.root <;> by_cases br : y=B.root <;> simp [kids,p,rt,br,Greedy.Child,eq_comm]
    · simp [kids,p,Greedy.Child]
    · by_cases br : y=B.root
      · subst y; simp [kids,p,Greedy.Child]
        exact fun m => ((B.mem x B.root).mp m).1 rfl
      · simpa [kids,p,Greedy.Child,br] using B.mem x y

@[simp] theorem graft_size (A B : Plan) :
    Fintype.card (graft A B).Node = Fintype.card A.Node+Fintype.card B.Node := Fintype.card_sum
@[simp] theorem graft_branch (A B : Plan) :
    (graft A B).kids (graft A B).root ≠ [] := by
  classical change (A.kids A.root).map (@Sum.inl A.Node B.Node) ++ (if A.root=A.root then [Sum.inr B.root] else []) ≠ []
  simp

theorem graft_tips (A B : Plan) :
    (graft A B).tips.card = (A.tips.erase A.root).card+B.tips.card := by
  classical
  let l := Function.Embedding.inl (β:=B.Node) (α:=A.Node)
  let r := Function.Embedding.inr (α:=A.Node) (β:=B.Node)
  let left := (A.tips.erase A.root).map l
  let right := B.tips.map r
  have disj : Disjoint left right := by
    apply disjoint_left.mpr
    rintro _ a b
    obtain ⟨_,_,rfl⟩ := mem_map.mp a
    obtain ⟨_,_,eq⟩ := mem_map.mp b
    cases eq
  have sets : (graft A B).tips = left ∪ right := by
    ext v; cases v with
    | inl x =>
      rw [mem_tips (graft A B) (Sum.inl x)]
      change ((A.kids x).map Sum.inl ++ (if x=A.root then [Sum.inr B.root] else [])) = [] ↔ _
      change _ ↔ Sum.inl x ∈ (left ∪ right : Finset (A.Node ⊕ B.Node))
      by_cases hx : x=A.root <;> simp [left,right,l,r,hx,and_comm,Function.Embedding.inl,Function.Embedding.inr,Function.Embedding.coeFn_mk,Sum.inl.injEq,Sum.inr.injEq]
    | inr y =>
      rw [mem_tips (graft A B) (Sum.inr y)]
      change (B.kids y).map Sum.inr = [] ↔ _
      change _ ↔ Sum.inr y ∈ (left ∪ right : Finset (A.Node ⊕ B.Node))
      simp [left,right,l,r,Function.Embedding.inl,Function.Embedding.inr,Function.Embedding.coeFn_mk,Sum.inl.injEq,Sum.inr.injEq]
  rw [sets,card_union_of_disjoint disj,card_map,card_map]

end Plan

/-- The actual arcs are selected parent edges and edges between consecutive
children. Each graft retains all arcs previously specified by either piece. -/
structure Figure where
  plan : Plan
  edge : plan.Node → plan.Node → Prop
  covered : ∀ (R : plan.Node → plan.Node → Prop), (∀ x, plan.Rule R x id) →
    ∀ u v, edge u v → R u v

namespace Figure
noncomputable def vertex : Figure := ⟨Plan.point,fun _ _ => False,fun _ _ _ _ e => e.elim⟩

private theorem last_map {U W : Type} (f : U → W) (L : List U) {u : U}
    (m : u ∈ L.getLast?) : f u ∈ (L.map f).getLast? := by
  induction L with
  | nil => simp at m
  | cons a L ih =>
    cases L with
    | nil => have h : u=a := Option.some.inj m.symm; rw [h]; rfl
    | cons b L => exact ih m

noncomputable def attach (A B : Figure) (parentArc previousArc : Bool) : Figure := by
  classical
  let P := A.plan.graft B.plan
  let edge : P.Node → P.Node → Prop :=
    fun u v => match u,v with
    | .inl x,.inl y => A.edge x y
    | .inr x,.inr y => B.edge x y
    | .inl x,.inr y => y=B.plan.root ∧
        ((parentArc=true ∧ x=A.plan.root) ∨ (previousArc=true ∧ x ∈ (A.plan.kids A.plan.root).getLast?))
    | .inr _,.inl _ => False
  refine ⟨P,edge,?_⟩
  intro R valid
  have left (x : A.plan.Node) :
      A.plan.Rule (fun u v => R (.inl u) (.inl v)) x id := by
    obtain ⟨out,path⟩ := valid (.inl x)
    let suffix : List (A.plan.Node ⊕ B.plan.Node) := if x=A.plan.root then [Sum.inr B.plan.root] else []
    change List.Chain' R ((A.plan.kids x).map (@Sum.inl A.plan.Node B.plan.Node) ++ suffix) at path
    refine ⟨fun y hy => out (.inl y) (List.mem_append_left _ (List.mem_map_of_mem _ hy)),
      (List.chain'_map Sum.inl).mp (List.chain'_append.mp path).1⟩
  have right (x : B.plan.Node) :
      B.plan.Rule (fun u v => R (.inr u) (.inr v)) x id := by
    obtain ⟨out,path⟩ := valid (.inr x)
    exact ⟨fun y hy => out (.inr y) (List.mem_map_of_mem _ hy),(List.chain'_map Sum.inr).mp path⟩
  rintro (u|u) (v|v) e
  · exact A.covered _ left _ _ e
  · obtain ⟨rfl,choice⟩ := e
    obtain ⟨out,path⟩ := valid (.inl A.plan.root)
    change ∀ y ∈ (A.plan.kids A.plan.root).map Sum.inl ++
      (if A.plan.root=A.plan.root then [Sum.inr B.plan.root] else []), R _ y at out
    change List.Chain' R ((A.plan.kids A.plan.root).map Sum.inl ++
      (if A.plan.root=A.plan.root then [Sum.inr B.plan.root] else [])) at path
    simp only [if_pos rfl] at out path
    rcases choice with ⟨_,rfl⟩|⟨_,last⟩
    · exact out _ (List.mem_append_right _ (by simp))
    · apply (List.chain'_append.mp path).2.2 _ _ _ (by simp)
      exact last_map Sum.inl _ last
  · exact False.elim e
  · exact B.covered _ right _ _ e

noncomputable def reverseShape (A : Figure) : MixedBrooms.Attachment.Turn.Labels.Shape :=
  ⟨A.plan.Node,A.plan.finite,A.plan.root,fun x y => A.edge y x⟩

end Figure
end SumnerLocal.ThreeArmBounds
