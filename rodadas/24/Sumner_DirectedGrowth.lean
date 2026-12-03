import Sumner_TwoSiteFamily

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Tail
open Finset Graft

/-- Add one new root, with just one arc from the old root to the new one. -/
noncomputable def add (A : Shape) : Shape :=
  ⟨Unit ⊕ A.Nodes,inferInstance,.inl (),fun i j =>
    (∃ a b, i = .inr a ∧ j = .inr b ∧ A.arc a b) ∨ (i = .inr A.root ∧ j = .inl ())⟩

noncomputable def grow (A : Shape) (r : ℕ) : Shape := Nat.rec A (fun _ B => add B) r

@[simp] theorem grow_succ (A : Shape) (r : ℕ) : grow A (r+1) = add (grow A r) := rfl

theorem size (A : Shape) (r : ℕ) : Fintype.card (grow A r).Nodes = Fintype.card A.Nodes+r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [add,ih]; omega

private theorem commute (A : Shape) (r : ℕ) : grow (add A) r = add (grow A r) := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg add ih

noncomputable def extendMap {V : Type} {A : Shape} (f : A.Nodes ↪ V) (v : V)
    (fresh : ∀ i, v ≠ f i) : (add A).Nodes ↪ V :=
  combine (⟨fun _ => v,fun _ _ _ => Subsingleton.elim _ _⟩ : Unit ↪ V) f (fun _ => fresh)

theorem extendEdges {V : Type} {R : V → V → Prop} {A : Shape} (f : A.Nodes ↪ V)
    (arcs : ∀ i j, A.arc i j → R (f i) (f j)) (v : V) (fresh : ∀ i, v ≠ f i)
    (arrow : R (f A.root) v) :
    ∀ i j, (add A).arc i j → R (extendMap f v fresh i) (extendMap f v fresh j) := by
  rintro i j (⟨a,b,rfl,rfl,ab⟩|⟨rfl,rfl⟩)
  · exact arcs a b ab
  · exact arrow

/-- Realize a directed continuation disjoint from an existing labelled copy. -/
theorem follow {V : Type} [Fintype V] (R : V → V → Prop) (L : List V) (A : Shape)
    (f : A.Nodes ↪ V) (arcs : ∀ i j, A.arc i j → R (f i) (f j))
    (nd : L.Nodup) (sep : ∀ j, f j ∉ L) (chain : List.Chain R (f A.root) L) :
    ∃ w ∈ f A.root :: L, Copy (grow A L.length) V R w := by
  induction L generalizing A with
  | nil => exact ⟨f A.root,by simp,f,rfl,arcs⟩
  | cons v L ih =>
    obtain ⟨arrow,rest⟩ := List.chain_cons.mp chain
    have fresh (j) : v ≠ f j := fun h => sep j (by simp [h])
    let g := extendMap f v fresh
    have free (i : (add A).Nodes) : g i ∉ L := by
      cases i with
      | inl _ => exact (List.nodup_cons.mp nd).1
      | inr j => exact fun h => sep j (List.mem_cons_of_mem _ h)
    obtain ⟨w,wm,cp⟩ := ih (add A) g (extendEdges f arcs v fresh arrow) (List.nodup_cons.mp nd).2 free rest
    rw [commute] at cp
    exact ⟨w,List.mem_cons_of_mem _ wm,cp⟩

/-- When a marked vertex has enough predecessors, delete it, place the old
root at one predecessor, and append the deleted vertex. -/
theorem high {A : Shape} {m N : ℕ} (good : Guaranteed (Copy A) m N)
    {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (v : V)
    (many : m ≤ (nb (rev R) v).card) (room : N+1 ≤ Fintype.card V) : Copy (add A) V R v := by
  classical
  let P := nb (rev R) v
  let D := (univ : Finset V).erase v
  have sub : P ⊆ D := fun z hz => mem_erase.mpr ⟨((ht _ _).mp ((mem_nb (rev R) v z).mp hz)).1,mem_univ _⟩
  let rel (x y : {z // z ∈ D}) := R x.val y.val
  obtain ⟨u,um,f,root,arcs⟩ := good _ rel (induced ht D) (restrictMarks D P)
    (by rw [card_restrict,inter_eq_right.mpr sub]; exact many)
    (by simp [D,card_erase_of_mem]; omega)
  let val : {z // z ∈ D} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let g := f.trans val
  have fresh j : v ≠ g j := (mem_erase.mp (f j).property).1.symm
  have edge : R (g A.root) v := by
    change R (f A.root).val v; rw [root]; exact (mem_nb (rev R) v u.val).mp (mem_filter.mp um).2
  exact ⟨extendMap g v fresh,rfl,extendEdges g arcs v fresh edge⟩

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Tail
