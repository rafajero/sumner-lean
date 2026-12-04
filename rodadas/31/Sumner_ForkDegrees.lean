import Sumner_MultipleForks

namespace SumnerLocal.ThreeArmBounds
open Finset MixedBrooms
open scoped Classical BigOperators

/-- In a rooted tree, the number of leaves in excess of one is the sum over
    all parents of the numbers of children in excess of one. -/
theorem Plan.terminal_excess (A : Plan) :
    A.tips.card - 1 = ∑ p : A.Node, ((A.kids p).length - 1) := by
  classical
  let vertices := (univ : Finset A.Node).erase A.root
  have count (p : A.Node) : (A.kids p).length = (vertices.filter (fun v => A.parent v = p)).card := by
    rw [← List.toFinset_card_of_nodup (A.nodup p)]
    congr 1
    ext x
    simp [vertices,A.mem,Greedy.Child]
  have edgeSum : (∑ p : A.Node, (A.kids p).length) = Fintype.card A.Node - 1 := by
    simp_rw [count]
    have eq := sum_card_fiberwise_eq_card_filter vertices (univ : Finset A.Node) A.parent
    simpa [vertices] using eq
  have split (x : A.Node) : (A.kids x).length = (A.kids x).length-1 + (if x ∉ A.tips then 1 else 0) := by
    cases hk : A.kids x <;> simp [A.mem_tips,hk]
  have sums := sum_congr (s₁ := (univ : Finset A.Node)) rfl (fun v _ => split v)
  rw [sum_add_distrib,sum_boole] at sums
  have compl : univ.filter (fun x => x ∉ A.tips) = univ \ A.tips := by ext x; simp
  rw [compl,edgeSum] at sums
  simp only [Nat.cast_id] at sums
  have partition := card_sdiff_add_card_eq_card (subset_univ A.tips)
  rw [card_univ] at partition
  have positive := Fintype.card_pos_iff.mpr (show Nonempty A.Node from ⟨A.root⟩)
  omega

namespace SignedTree

noncomputable def backCount (T : SignedTree) (p : T.X) := (univ.filter (T.Back p)).card

private theorem component_kids (T : SignedTree) (h : T.Heads) (x : T.Part h) :
    ((T.component h).kids x).length = T.backCount x.val := by
  classical
  let A := T.component h
  let U := (A.kids x).toFinset
  let incl : T.Part h ↪ T.X := Function.Embedding.subtype _
  have image : U.map incl = univ.filter (T.Back x.val) := by
    ext z; constructor
    · intro hz
      obtain ⟨v,m,rfl⟩ := mem_map.mp hz
      exact mem_filter.mpr ⟨mem_univ _,(T.part_child h x v).mp ((A.mem x v).mp (List.mem_toFinset.mp m))⟩
    · intro hz
      have back := (mem_filter.mp hz).2
      let v : T.Part h := ⟨z,(T.head_back back.1 back.2.2).trans ((congrArg T.head back.2.1).trans x.property)⟩
      refine mem_map.mpr ⟨v,?_,rfl⟩
      simpa only [U,List.mem_toFinset] using ((A.mem x v).mpr ((T.part_child h x v).mpr back))
  have sizes := congrArg Finset.card image
  have original : U.card = (A.kids x).length := List.toFinset_card_of_nodup (A.nodup x)
  have mapped : (U.map incl).card = U.card := card_map _
  exact original.symm.trans (mapped.symm.trans sizes)

theorem demand_by_degree (T : SignedTree) (s : T.Source) :
    T.totalDemand = ∑ x : T.X, (T.backCount x - 1) := by
  classical
  let f (x : T.X) := T.backCount x - 1
  have part (h : T.Heads) : T.demand h = ∑ x ∈ univ.filter (fun x => T.block s x = h), f x := by
    change (T.component h).tips.card - 1 = _
    rw [(T.component h).terminal_excess]
    rw [sum_subtype _ (p := fun x => T.head x = h.val) (fun x => by simp [block,Subtype.ext_iff]) f]
    exact sum_congr rfl (fun x _ => congrArg (fun m => m-1) (T.component_kids h x))
  exact (sum_congr rfl (fun h _ => part h)).trans (sum_fiberwise univ (T.block s) f)

end SignedTree

namespace Rooting
variable {W : Type} [Fintype W] [DecidableEq W] {D : W → W → Prop} [DecidableRel D]

/-- The following two numbers use just the input arcs and parent map. -/
noncomputable def extraByDegrees (a : Rooting D) : ℕ :=
  ∑ x : W, ((univ.filter (fun y => y ≠ a.root ∧ a.parent y = x ∧ D y x)).card - 1)

noncomputable def forwardParents (a : Rooting D) : ℕ :=
  (univ.filter (fun x => ∃ y, y ≠ a.root ∧ a.parent y = x ∧ D x y)).card

theorem demand_eq_input (a : Rooting D) (source : ∀ y, ¬D y a.root) :
    a.signed.totalDemand = a.extraByDegrees := by
  classical
  rw [a.signed.demand_by_degree (a.signed_source source)]
  apply sum_congr rfl
  intro x _
  apply congrArg (fun n : ℕ => n-1)
  exact congrArg Finset.card (filter_congr (fun y _ => a.back_iff x y))

theorem supports_eq_input (a : Rooting D) : a.signed.supports.card = a.forwardParents := by
  classical
  apply congrArg Finset.card
  apply filter_congr
  intro x _
  change (∃ y, y ≠ a.root ∧ a.parent y = x ∧ @decide (D (a.parent y) y) (Classical.propDecidable _) = true) ↔ _
  simp only [decide_eq_true_eq]
  constructor <;> rintro ⟨y,ny,rfl,edge⟩ <;> exact ⟨y,ny,rfl,edge⟩

theorem at_sumner_by_degrees (a : Rooting D) (source : ∀ y, ¬D y a.root)
    (n2 : 2 ≤ Fintype.card W) (budget : 2*a.extraByDegrees+1 ≤ a.forwardParents)
    {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (room : 2*Fintype.card W-2 ≤ Fintype.card V) :
    ∃ f : W ↪ V, ∀ u v, D u v → R (f u) (f v) := by
  apply a.multiple_forks_on source n2 _ R ht room
  rwa [a.demand_eq_input source,a.supports_eq_input]

end Rooting
end SumnerLocal.ThreeArmBounds
