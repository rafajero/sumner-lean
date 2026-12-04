import Sumner_MultipleForks

namespace SumnerLocal.ThreeArmBounds.SignedTree
open Finset MixedBrooms
open scoped Classical

/-- Original labels belonging to a list of backward components. -/
noncomputable def members (T : SignedTree) (s : T.Source) (L : List T.Heads) : Finset T.X :=
  univ.filter (fun x => T.block s x ∈ L)

theorem mem_members (T : SignedTree) (s : T.Source) (L : List T.Heads) (x : T.X) :
    x ∈ T.members s L ↔ T.block s x ∈ L := by simp [members]

theorem members_cons_card (T : SignedTree) (s : T.Source) (h : T.Heads) (L : List T.Heads)
    (fresh : h ∉ L) : (T.members s (h::L)).card = Fintype.card (T.Part h) + (T.members s L).card := by
  classical
  let first := univ.filter (fun x : T.X => T.head x=h.val)
  have split : T.members s (h::L) = first ∪ T.members s L := by
    ext x
    simp only [T.mem_members,mem_union,mem_filter,mem_univ,true_and,List.mem_cons,first]
    exact or_congr_left (Subtype.ext_iff)
  have apart : Disjoint first (T.members s L) := by
    apply disjoint_left.mpr
    intro x hx rest
    have same : T.block s x=h := Subtype.ext (mem_filter.mp hx).2
    exact fresh (same ▸ (T.mem_members s L x).mp rest)
  rw [split,card_union_of_disjoint apart]
  have count : Fintype.card (T.Part h) = first.card := Fintype.card_subtype _
  rw [count]

/-- Extra positions for this order. Later components still have all their
original positions available when the first component is embedded. -/
noncomputable def reserve (T : SignedTree) (s : T.Source) : List T.Heads → ℕ
  | [] => 0
  | h :: L => max (T.demand h - (T.members s L).card) (T.reserve s L)

theorem reserve_le (T : SignedTree) (s : T.Source) (L : List T.Heads) (b : ℕ)
    (bound : ∀ h ∈ L, T.demand h ≤ b) : T.reserve s L ≤ b := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons h L ih =>
    exact max_le ((Nat.sub_le _ _).trans (bound h (List.mem_cons_self _ _)))
      (ih (fun k hk => bound k (List.mem_cons_of_mem _ hk)))

/-- Two distinct forks with two terminals each require one shared dummy in
this order. This is the charge of this embedding rule. -/
theorem pair_reserve (T : SignedTree) (s : T.Source) (a b : T.Heads)
    (first : T.demand a=1) (second : T.demand b=1) :
    T.reserve s [a,b] = 1 := by
  have empty : T.members s [] = ∅ := by ext x; simp [members]
  simp [reserve,first,second,empty]

/-- The map is constrained only on the real labels whose head is in L.
The ambient type stays fixed when used positions are removed. -/
structure Packing (T : SignedTree) (s : T.Source) {V : Type} (R : V → V → Prop)
    (L : List T.Heads) (S : Finset V) (f : T.X → V) : Prop where
  inside : ∀ x, T.block s x ∈ L → f x ∈ S
  inj : ∀ x y, T.block s x ∈ L → T.block s y ∈ L → f x=f y → x=y
  arcs : ∀ x y, T.block s x ∈ L → T.Back y x → R (f x) (f y)

private theorem back_block (T : SignedTree) (s : T.Source) {x y : T.X} (b : T.Back y x) :
    T.block s x=T.block s y := Subtype.ext ((T.head_back b.1 b.2.2).trans (congrArg T.head b.2.1))

/-- Embed an entire list in a tournament pool of its order plus its reserve.
Only the actual images are removed at each step. -/
theorem pack_components (T : SignedTree) (s : T.Source) {V : Type} [Fintype V]
    (fallback : T.X → V) (R : V → V → Prop) (ht : Tournament R) (L : List T.Heads)
    (distinct : L.Nodup) (S : Finset V)
    (room : (T.members s L).card + T.reserve s L ≤ S.card) :
    ∃ f, T.Packing s R L S f := by
  classical
  induction L generalizing S with
  | nil =>
    exact ⟨fallback,⟨by simp,by simp,by simp⟩⟩
  | cons h L ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    rw [T.members_cons_card s h L fresh] at room
    change Fintype.card (T.Part h) + (T.members s L).card +
      max (T.demand h - (T.members s L).card) (T.reserve s L) ≤ S.card at room
    let E (a b : (↑S : Type)) := R b.val a.val
    have law : Tournament E := tournament_reverse (tournament_pull ht Subtype.val_injective)
    have one : Fintype.card (T.Part h)+(T.component h).tips.card ≤ Fintype.card (↑S : Type)+1 := by
      rw [Fintype.card_coe]
      dsimp only [demand] at room
      omega
    obtain ⟨into,rule⟩ := (T.component h).embed E law one
    let g : T.Part h ↪ V := into.trans ⟨Subtype.val,Subtype.val_injective⟩
    let used := univ.map g
    have hit (x : T.Part h) : g x ∈ used := mem_map.mpr ⟨x,mem_univ _,rfl⟩
    have subset : used ⊆ S := by
      rintro _ v
      obtain ⟨x,_,rfl⟩ := mem_map.mp v
      exact (into x).property
    have size : used.card=Fintype.card (T.Part h) := by simp [used]
    have remaining : (T.members s L).card+T.reserve s L ≤ (S \ used).card := by
      rw [card_sdiff subset,size]; omega
    obtain ⟨old,tail⟩ := ih nd (S \ used) remaining
    let f (x : T.X) := if e : T.block s x=h then g ⟨x,congrArg Subtype.val e⟩ else old x
    have head_value (x : T.X) (e : T.block s x=h) : f x=g ⟨x,congrArg Subtype.val e⟩ := dif_pos e
    have tail_value (x : T.X) (e : T.block s x≠h) : f x=old x := dif_neg e
    have rest {x : T.X} (m : T.block s x ∈ h::L) (e : T.block s x≠h) :
        T.block s x ∈ L := (List.mem_cons.mp m).resolve_left e
    have outside {x : T.X} (m : T.block s x ∈ L) : old x ∉ used :=
      (mem_sdiff.mp (tail.inside x m)).2
    refine ⟨f,⟨?_,?_,?_⟩⟩
    · intro x m
      by_cases e : T.block s x=h
      · rw [head_value x e]; exact subset (hit _)
      · rw [tail_value x e]; exact (mem_sdiff.mp (tail.inside x (rest m e))).1
    · intro x y mx my eq
      by_cases ex : T.block s x=h <;> by_cases ey : T.block s y=h
      · rw [head_value x ex,head_value y ey] at eq
        exact congrArg Subtype.val (g.injective eq)
      · rw [head_value x ex,tail_value y ey] at eq
        exact False.elim (outside (rest my ey) (eq ▸ hit _))
      · rw [tail_value x ex,head_value y ey] at eq
        exact False.elim (outside (rest mx ex) (eq.symm ▸ hit _))
      · rw [tail_value x ex,tail_value y ey] at eq
        exact tail.inj x y (rest mx ex) (rest my ey) eq
    · intro x y mx back
      have same := T.back_block s back
      by_cases ex : T.block s x=h
      · have ey := same.symm.trans ex
        rw [head_value x ex,head_value y ey]
        let a : T.Part h := ⟨x,congrArg Subtype.val ex⟩
        let b : T.Part h := ⟨y,congrArg Subtype.val ey⟩
        exact (rule b).1 a (((T.component h).mem b a).mpr ((T.part_child h b a).mpr back))
      · rw [tail_value x ex,tail_value y (fun e => ex (same.trans e))]
        exact tail.arcs x y (rest mx ex) back

end SumnerLocal.ThreeArmBounds.SignedTree
