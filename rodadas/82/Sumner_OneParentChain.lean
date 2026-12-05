import Sumner_SingleRow
import Sumner_RouteSearch

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.OneParentChain
open Finset Sites MixedBrooms.Attachment.Graft
open scoped Classical
variable {H L V : Type} [Fintype H] [DecidableEq H] [Fintype L] [Fintype V]

theorem outside_path (f : H → V) (q : H) (path : List H) (z : V) {j : H}
    (first : j≠q) (rest : j∉path) : place f q path z j=f j := by
  induction path generalizing f q with
  | nil => simp [place,first]
  | cons w ws ih =>
    have miss : j≠w ∧ j∉ws := by simpa only [List.mem_cons,not_or] using rest
    simp only [place]
    rw [ih _ _ miss.1 miss.2]
    simp [first,miss.1]

noncomputable def slots (f : H ↪ V) (q : H) (z : V) : Finset V :=
  (insert (f q) (free f)).erase z

/-- The vacant sites are determined solely by the endpoints. The final images
are injective even if some intermediate partial core would violate an arc. -/
theorem construct (f : H ↪ V) (q : H) (path : List H) (z : V) (fresh : z∈free f) :
    ∃ g : H ↪ V, (∀ i, g i=place f q path z i) ∧ free g=slots f q z := by
  classical
  let G := Gap.mk f q
  let T := travel G path
  have room (v : V) : v∈G.room ↔ v=f q ∨ v∈free f := by
    rw [G.in_room,mem_free]
    change (∀ i, i≠q → f i≠v) ↔ _
    constructor
    · intro h
      by_cases e : v=f q
      · exact Or.inl e
      · exact Or.inr (fun i => by by_cases a : i=q; exact a ▸ Ne.symm e; exact h i a)
    · rintro (rfl|avail) i ne
      · exact fun e => ne (f.injective e)
      · exact avail i
  have same : T.room=G.room := terminal_room _ _
  have openZ : z∈T.room := same.symm ▸ (room z).mpr (Or.inr fresh)
  refine ⟨T.close z openZ,congrFun (place_eq G path z openZ),?_⟩
  ext v
  rw [T.free_close openZ v,same,room]
  simp only [slots,mem_erase,mem_insert]

noncomputable def residual (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (f : H ↪ V) (q : H) (z : V) (a : L) (l : L) : Finset V :=
  if l=a then ∅ else candidates R (slots f q z) (s l) (f (p l))

/-- Exactly one exceptional leaf may have its parent moved. Its new list and
the critical columns of the other leaves suffice for every partial target.
Any leaf, including one with a stationary parent, may use the released site. -/
theorem gain_iff (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (f : H ↪ V) (q : H) (path : List H) (z : V) (a : L) (k : ℕ) (fresh : z∈free f)
    (others : ∀ l, l≠a → p l≠q ∧ p l∉path) :
    let u := place f q path z
    let O := residual R p s f q z a
    let A := candidates R (slots f q z) (s a) (u (p a))
    (∃ g : H ↪ V, (∀ i, g i=u i) ∧ TerminalPair.Legal D R g ∧
       ∃ idx : Fin k ↪ L, Extends D R (p ∘ idx) (s ∘ idx) g) ↔
      (∀ i j, D i j → R (u i) (u j)) ∧
      (k≤rank O ∨ (k=rank O+1 ∧ ∃ y∈A, y∉CriticalColumns.forced O)) := by
  classical
  dsimp only
  let u := place f q path z
  let O := residual R p s f q z a
  let A := candidates R (slots f q z) (s a) (u (p a))
  obtain ⟨g,images,room⟩ := construct f q path z fresh
  have blank : O a=∅ := by simp [O,residual]
  have rows : board R p s g=SingleRow.write O a A := by
    funext l
    by_cases e : l=a
    · subst l; simp [board,room,images,SingleRow.write,A,u]
    · have fixed := outside_path f q path z (others l e).1 (others l e).2
      simp only [board,room,images,fixed,SingleRow.write,e,if_false,O,residual]
  have rhs := SingleRow.threshold blank A k
  constructor
  · rintro ⟨h,atSites,legal,extension⟩
    have eq : h=g := Function.Embedding.ext (fun i => (atSites i).trans (images i).symm)
    subst h
    refine ⟨fun i j arc => by rw [← images,← images]; exact legal i j arc,?_⟩
    have yes := (partial_iff D R p s g legal k).mpr extension
    exact rhs.mp (rows ▸ yes)
  · rintro ⟨arcs,test⟩
    have legal : TerminalPair.Legal D R g := fun i j arc => by rw [images,images]; exact arcs i j arc
    refine ⟨g,images,legal,(partial_iff D R p s g legal k).mp ?_⟩
    rw [rows]
    exact rhs.mpr test

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.OneParentChain
