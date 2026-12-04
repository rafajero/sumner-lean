import Sumner_OrderedTrees

namespace SumnerLocal.ThreeArmBounds
open Finset MixedBrooms
open scoped Classical

theorem tournament_pull {U V : Type} {R : V → V → Prop} (ht : Tournament R)
    {f : U → V} (inj : Function.Injective f) : Tournament (fun x y => R (f x) (f y)) := by
  intro x y; exact (ht _ _).trans (and_congr_left (fun _ => not_congr ⟨@inj x y,congrArg f⟩))

theorem tournament_reverse {V : Type} {R : V → V → Prop} (ht : Tournament R) :
    Tournament (fun x y => R y x) := fun x y => (ht y x).trans (and_congr_left (fun _ => ne_comm))

namespace Plan

/-- A packet rule may permute the child positions at one event to realize
additional arcs between siblings. Permutations may depend on the tournament. -/
def Permutable (A : Plan) (B : A.Node → A.Node → Prop) :=
  ∀ R : A.Node → A.Node → Prop, Tournament R → ∃ e : Equiv.Perm A.Node,
    (∀ p y, Greedy.Child A.parent A.root p (e y) ↔ Greedy.Child A.parent A.root p y) ∧
    ∀ u v, B u v → R (e u) (e v)

private def PacketRule (A : Plan) (B : A.Node → A.Node → Prop) (E : ℕ → ℕ → Prop)
    (p : A.Node) (f : A.Node → ℕ) :=
  (∀ y, Greedy.Child A.parent A.root p y → E (f p) (f y)) ∧
  ∀ u v, Greedy.Child A.parent A.root p u → Greedy.Child A.parent A.root p v → B u v → E (f u) (f v)

private theorem packets_label (A : Plan) (B) (ok : A.Permutable B) (E) (ht : Tournament E) :
    Greedy.CanLabel A.parent A.root E (A.PacketRule B E) := by
  classical
  intro p i S sz avail
  let K := Greedy.Child A.parent A.root p
  let q : {y // K y} ≃ (↑S : Type) := Fintype.equivOfCardEq (by rw [Fintype.card_coe]; exact sz.symm)
  let a (y : A.Node) : ℕ := if h : K y then (q ⟨y,h⟩).val else S.sup id+1+A.serial y
  have good {y} (hy : K y) : a y ∈ S := by simp only [a,dif_pos hy]; exact (q ⟨y,hy⟩).property
  have high {y} (hy : ¬ K y) : S.sup id < a y := by
    rw [show a y = S.sup id+1+A.serial y from dif_neg hy]; omega
  have inj : Function.Injective a := by
    intro u v eq
    by_cases hu : K u <;> by_cases hv : K v
    · exact congrArg Subtype.val (q.injective (Subtype.ext (by simpa only [a,dif_pos hu,dif_pos hv] using eq)))
    · exact False.elim ((Nat.not_lt_of_ge (le_sup (f:=id) (good hu))) (eq ▸ high hv))
    · exact False.elim ((Nat.not_lt_of_ge (le_sup (f:=id) (good hv))) (eq ▸ high hu))
    · apply A.serial.injective; simpa only [a,dif_neg hu,dif_neg hv,Nat.add_right_inj] using eq
  obtain ⟨e,stable,arcs⟩ := ok _ (tournament_pull ht inj)
  let g := fun y => a (e y)
  have mem {y} (hy : K y) : g y ∈ S := good ((stable p y).mpr hy)
  refine ⟨g,⟨fun _ hy => mem hy,fun _ _ _ _ eq => e.injective (inj eq),?_⟩,?_⟩
  · intro j hj
    let w := q.symm ⟨j,hj⟩
    refine ⟨e.symm w.val,(stable p _).mp (by rw [e.apply_symm_apply]; exact w.property),?_⟩
    change a (e (e.symm w.val))=j
    rw [e.apply_symm_apply]; simp only [a,dif_pos w.property]
    exact congrArg Subtype.val (q.apply_symm_apply ⟨j,hj⟩)
  · intro b bx same
    refine ⟨fun y hy => ?_,fun u v hu hv h => ?_⟩
    · rw [bx,same _ hy]; exact (avail _ (mem hy)).2
    · rw [same _ hu,same _ hv]; exact arcs _ _ h

/-- Generic form of the round-29 greedy embedding with independent
permutations on the child packets. -/
theorem embed_packets (A : Plan) (B : A.Node → A.Node → Prop) (ok : A.Permutable B)
    (siblings : ∀ u v, B u v → ∃ p, Greedy.Child A.parent A.root p u ∧ Greedy.Child A.parent A.root p v)
    {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (room : Fintype.card A.Node+A.tips.card ≤ Fintype.card V+1) :
    ∃ f : A.Node ↪ V, (∀ p y, Greedy.Child A.parent A.root p y → R (f p) (f y)) ∧
      ∀ u v, B u v → R (f u) (f v) := by
  classical
  have pos := Fintype.card_pos_iff.mpr (show Nonempty A.Node from ⟨A.root⟩)
  obtain ⟨last,_,high⟩ := exists_max_image (univ : Finset A.Node) A.serial ⟨A.root,mem_univ _⟩
  have tip : last∈A.tips := by
    apply (A.mem_tips _).mpr
    by_contra ne
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨yr,eq⟩ := (A.mem _ _).mp hy
    have lt := A.prior _ yr; rw [eq] at lt
    exact (Nat.not_lt_of_ge (high _ (mem_univ _))) lt
  have := card_pos.mpr (show A.tips.Nonempty from ⟨_,tip⟩)
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v,E,law,tail,feedback,unique,real⟩ := Greedy.ordered_host R ht
  have localRule : Greedy.Local A.parent A.root (A.PacketRule B E) := by
    intro p a b ep same h
    exact ⟨fun y hy => ep ▸ same y hy ▸ h.1 y hy,
      fun u v hu hv edge => same u hu ▸ same v hv ▸ h.2 _ _ hu hv edge⟩
  obtain ⟨L⟩ := Greedy.schedule A.root_parent tail localRule (packets_label A B ok E law)
    A.serial A.first A.prior (Fintype.card V)
  have leafEq : univ.filter (Greedy.Leaf A.parent A.root) = A.tips := by
    ext j; simp only [mem_filter,mem_univ,true_and,mem_tips,Greedy.Leaf]
    constructor
    · intro missing; by_contra hn
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ hn
      exact missing ⟨y,(A.mem _ _).mp hy⟩
    · rintro hn ⟨y,hy⟩
      have m := (A.mem _ _).mpr hy; simp [hn] at m
  have inside := Greedy.fits L feedback (by simpa only [leafEq] using room)
  let f : A.Node ↪ V := ⟨fun y => v (L.time y),fun a b eq => L.time.injective (unique _ _ (inside a) (inside b) eq)⟩
  refine ⟨f,fun p y hy => real _ _ (inside p) (inside y) ((L.fired _ (inside p)).1 y hy),?_⟩
  intro u w h
  obtain ⟨p,hu,hw⟩ := siblings _ _ h
  exact real _ _ (inside u) (inside w) ((L.fired _ (inside p)).2 _ _ hu hw h)

end Plan
end SumnerLocal.ThreeArmBounds
