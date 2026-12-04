import Sumner_PathClass

namespace SumnerLocal.ThreeArmBounds
open Finset MixedBrooms
open scoped Classical

/-- Removing one exceptional child makes the parent map injective on
non-root vertices. Its image misses all terminals. -/
theorem Plan.fork_tips (A : Plan) (w : A.Node)
    (unique : ∀ p x y, Greedy.Child A.parent A.root p x →
      Greedy.Child A.parent A.root p y → x≠w → y≠w → x=y) : A.tips.card ≤ 2 := by
  classical
  let S := ((univ : Finset A.Node).erase A.root).erase w
  have props (x : (↑S : Type)) : x.val≠w ∧ x.val≠A.root :=
    ⟨(mem_erase.mp x.property).1,(mem_erase.mp (mem_erase.mp x.property).2).1⟩
  let f (x : (↑S : Type)) : {v : A.Node // v∉A.tips} :=
    ⟨A.parent x,fun m => by
      have child := (A.mem _ _).mpr (show Greedy.Child A.parent A.root (A.parent x) x from ⟨(props x).2,rfl⟩)
      rw [(A.mem_tips _).mp m] at child
      exact List.not_mem_nil _ child⟩
  have inj : Function.Injective f := by
    intro u v eq
    exact Subtype.ext (unique _ _ _ ⟨(props u).2,rfl⟩ ⟨(props v).2,(congrArg Subtype.val eq).symm⟩
      (props u).1 (props v).1)
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_subtype_compl,Fintype.card_coe] at le
  have large := pred_card_le_card_erase (s:=(univ : Finset A.Node).erase A.root) (a:=w)
  rw [card_erase_of_mem (mem_univ _),card_univ] at large
  change _ ≤ S.card at large
  have bound := A.tips.card_le_univ
  omega

namespace SignedTree

/-- One exceptional backward child. Removing its edge leaves a downward
forest of paths; if a bifurcation occurs, it has exactly two children. -/
def OneFork (T : SignedTree) (w : T.X) :=
  T.Back (T.par w) w ∧ ∀ p x y, T.Back p x → T.Back p y → x≠w → y≠w → x=y

noncomputable def oneExtra (T : SignedTree) (s : T.Source) (w : T.X) (nr : w≠T.root) :
    T.Padding := ⟨Unit,inferInstance,fun _ => T.block s w,fun _ e => nr ((T.head_info s w).2.2.mp e)⟩

theorem one_capacity (T : SignedTree) (s : T.Source) {w : T.X} (fork : T.OneFork w) :
    (T.oneExtra s w fork.1.1).Capacity s := by
  classical
  let P := T.oneExtra s w fork.1.1
  intro h
  let a := P.incl s h
  by_cases eq : T.block s w=h
  · let w' : T.Part h := ⟨w,congrArg Subtype.val eq⟩
    have tips : (T.component h).tips.card ≤ 2 := by
      apply Plan.fork_tips _ w'
      intro p x y bx by' nx ny
      exact Subtype.ext (fork.2 _ _ _ ((T.part_child h p x).mp bx) ((T.part_child h p y).mp by')
        (fun e => nx (Subtype.ext e)) (fun e => ny (Subtype.ext e)))
    have strict := Fintype.card_lt_of_injective_not_surjective a a.injective (by
      intro surj
      obtain ⟨x,hx⟩ := surj (⟨.inr (),eq⟩ : P.Fiber s h)
      exact Sum.noConfusion (congrArg Subtype.val hx))
    change _ ≤ Fintype.card (P.Fiber s h)+1
    omega
  · have different (u : T.Part h) : u.val≠w := by
      intro uw; apply eq; apply Subtype.ext; exact uw ▸ u.property
    have tips : (T.component h).tips.card ≤ 1 := by
      apply Plan.unary_tips
      intro p x y bx by'
      exact Subtype.ext (fork.2 _ _ _ ((T.part_child h p x).mp bx) ((T.part_child h p y).mp by')
        (different x) (different y))
    have le := Fintype.card_le_of_injective a a.injective
    change _ ≤ Fintype.card (P.Fiber s h)+1
    omega

theorem one_budget_iff (T : SignedTree) (s : T.Source) {w : T.X} (nr : w≠T.root)
    (n2 : 2≤Fintype.card T.X) :
    let A := (T.oneExtra s w nr).flat s
    (Fintype.card A.Node+A.tips.card≤2*Fintype.card T.X-2+1) ↔ 3≤T.supports.card := by
  simpa [oneExtra] using (T.oneExtra s w nr).fits_sumner_iff s n2

theorem one_fork_sumner (T : SignedTree) (s : T.Source) {w : T.X} (fork : T.OneFork w)
    (n2 : 2≤Fintype.card T.X) (support : 3≤T.supports.card)
    {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (room : 2*Fintype.card T.X-2≤Fintype.card V) :
    ∃ f : T.X ↪ V, ∀ u v, T.Arc u v → R (f u) (f v) := by
  apply (T.oneExtra s w fork.1.1).at_sumner s (T.one_capacity s fork) n2 _ R ht room
  simpa [oneExtra] using support

end SignedTree
end SumnerLocal.ThreeArmBounds
