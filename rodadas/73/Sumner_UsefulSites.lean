import Sumner_TightExit
import Mathlib.Data.Fin.Tuple.Basic

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites
open Finset
open scoped Classical
variable {L V : Type} [Fintype L] {m : ℕ}

/-- The occupied site x is provisionally available to exactly the extra eligible leaves. -/
noncomputable def releaseSite (t : L → Finset V) (x : V) (allows : L → Prop) (l : L) : Finset V :=
  if allows l then insert x (t l) else t l

theorem mem_releaseSite (t : L → Finset V) (x v : V) (allows : L → Prop) (l : L) :
    v ∈ releaseSite t x allows l ↔ v ∈ t l ∨ v=x ∧ allows l := by
  classical by_cases h : allows l <;> simp [releaseSite,h,or_comm]

/-- From each unmatched leaf, follow an eligible old site back to its matched leaf.
Allowing a matched edge in both directions adds only a self-step. -/
inductive Alternates (t : L → Finset V) (a : Fin m ↪ L) (b : Fin m ↪ V) : L → Prop where
  | root {l} (unused : ∀ j, a j ≠ l) : Alternates t a b l
  | step {l} (prior : Alternates t a b l) (j : Fin m) (edge : b j ∈ t l) : Alternates t a b (a j)

/-- Any leaf reached by this search can be left uncovered while retaining every
one of the old matched sites. We use finite Hall on the transposed board. -/
theorem expose (t : L → Finset V) (a : Fin m ↪ L) (b : Fin m ↪ V)
    (ok : ∀ j, b j ∈ t (a j)) {l : L} (hit : Alternates t a b l) :
    ∃ c : Fin m ↪ L, (∀ j, b j ∈ t (c j)) ∧ ∀ j, c j ≠ l := by
  classical
  let rows (j : Fin m) := univ.filter (fun u : L => b j ∈ t u)
  have edge (j : Fin m) (u : L) : u ∈ rows j ↔ b j ∈ t u := by simp [rows]
  by_contra impossible
  have blocked : ¬∃ x ∈ ({l} : Finset L), ∃ c : Fin m ↪ L, ∀ j, c j ∈ drop rows x j := by
    rintro ⟨x,hx,c,h⟩
    have : x=l := mem_singleton.mp hx
    subst x
    exact impossible ⟨c,fun j => (edge _ _).mp ((mem_drop _ _ _ _).mp (h j)).2,
      fun j => ((mem_drop _ _ _ _).mp (h j)).1⟩
  obtain ⟨K,sz,covered⟩ := tight_set rows {l} ⟨a,fun j => (edge _ _).mpr (ok j)⟩ blocked
  have equality : K.map a=K.biUnion rows := eq_of_subset_of_card_le (by
    intro u hu; obtain ⟨j,hj,rfl⟩ := mem_map.mp hu
    exact mem_biUnion.mpr ⟨j,hj,(edge _ _).mpr (ok j)⟩) (by simp [sz])
  have outside {u : L} (h : Alternates t a b u) : u ∉ K.map a := by
    induction h with
    | root unused =>
      intro hu; obtain ⟨j,_,eq⟩ := mem_map.mp hu; exact unused j eq
    | step _ j hstep ih =>
      intro hu
      obtain ⟨i,hi,eq⟩ := mem_map.mp hu
      have hj : j ∈ K := a.injective eq ▸ hi
      apply ih
      rw [equality]
      exact mem_biUnion.mpr ⟨j,hj,(edge _ _).mpr hstep⟩
  exact outside hit (equality.symm ▸ covered (mem_singleton_self l))

private def prepend {X : Type} (x : X) (v : Fin m ↪ X) (fresh : ∀ j, v j ≠ x) :
    Fin (m+1) ↪ X where
  toFun := Fin.cons x v
  inj' := Fin.cons_injective_iff.mpr ⟨fun ⟨j,h⟩ => fresh j h,v.injective⟩

private theorem extend (t : L → Finset V) (c : Fin m ↪ L) (b : Fin m ↪ V)
    (ok : ∀ j, b j ∈ t (c j)) {l : L} {x : V} (hl : ∀ j, c j ≠ l)
    (hx : ∀ j, b j ≠ x) (edge : x ∈ t l) : Matches t (m+1) := by
  refine ⟨prepend l c hl,prepend x b hx,?_⟩
  intro j
  induction j using Fin.cases with
  | zero => simpa [prepend] using edge
  | succ j => simpa [prepend] using ok j

/-- In a maximum matching every old neighbour of a reachable leaf is matched. -/
theorem neighbor_matched (t : L → Finset V) (a : Fin m ↪ L) (b : Fin m ↪ V)
    (ok : ∀ j, b j ∈ t (a j)) (maximum : rank t=m) {l : L} (hit : Alternates t a b l)
    {x : V} (edge : x ∈ t l) : ∃ j, b j=x := by
  classical
  by_contra! absent
  obtain ⟨c,good,freeLeaf⟩ := expose t a b ok hit
  have bound := (matches_iff _ _).mp (extend t c b good freeLeaf absent edge)
  omega

/-- A single alternating search gives the exact list of productive sites for
all choices of x and its incidence. The list is independent of the maximum matching. -/
theorem useful_iff (t : L → Finset V) (a : Fin m ↪ L) (b : Fin m ↪ V)
    (ok : ∀ j, b j ∈ t (a j)) (maximum : rank t=m)
    (x : V) (fresh : ∀ j, b j ≠ x) (allows : L → Prop) :
    m < rank (releaseSite t x allows) ↔ ∃ l, Alternates t a b l ∧ allows l := by
  classical
  constructor
  · intro bigger
    by_contra! blocked
    let K := univ.filter (fun j : Fin m => Alternates t a b (a j))
    let other := (univ : Finset (Fin m)) \ K
    have small := cover_bound (releaseSite t x allows) (other.map a) (K.map b) (by
      intro l outside v hv
      have hit : Alternates t a b l := by
        by_contra h
        have used : ∃ j, a j=l := by by_contra! none; exact h (.root none)
        obtain ⟨j,rfl⟩ := used
        exact outside (mem_map.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,fun hk => h (mem_filter.mp hk).2⟩,rfl⟩)
      rcases (mem_releaseSite _ _ _ _ _).mp hv with old | ⟨_,extra⟩
      · obtain ⟨j,rfl⟩ := neighbor_matched t a b ok maximum hit old
        exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,.step hit j old⟩,rfl⟩
      · exact False.elim (blocked l hit extra))
    have total : other.card+K.card=m := by
      simpa [other] using card_sdiff_add_card_eq_card (show K ⊆ univ from subset_univ _)
    rw [card_map,card_map] at small
    omega
  · rintro ⟨l,hit,allowed⟩
    obtain ⟨c,good,freeLeaf⟩ := expose t a b ok hit
    exact (matches_iff _ _).mp (extend (releaseSite t x allows) c b
      (fun j => (mem_releaseSite _ _ _ _ _).mpr (Or.inl (good j))) freeLeaf fresh
      ((mem_releaseSite _ _ _ _ _).mpr (Or.inr ⟨rfl,allowed⟩)))

/-- Releasing a previously unavailable site can add at most one leaf. -/
theorem one_site_bound (t : L → Finset V) (x : V) (allows : L → Prop)
    (closed : ∀ l, x ∉ t l) : rank (releaseSite t x allows) ≤ rank t+1 := by
  have back : drop (releaseSite t x allows) x=t := by
    funext l; ext v; rw [mem_drop,mem_releaseSite]
    constructor
    · rintro ⟨ne,old | ⟨eq,_⟩⟩
      · exact old
      · exact False.elim (ne eq)
    · exact fun old => ⟨fun eq => closed l (eq ▸ old),Or.inl old⟩
  simpa only [back] using (delete_bounds (releaseSite t x allows) x).1

theorem commute (t : L → Finset V) (x z : V) (allows : L → Prop) (different : x ≠ z) :
    drop (releaseSite t x allows) z=releaseSite (drop t z) x allows := by
  funext l; ext v
  rw [mem_drop,mem_releaseSite,mem_releaseSite,mem_drop]
  constructor
  · rintro ⟨ne,old | extra⟩
    · exact Or.inl ⟨ne,old⟩
    · exact Or.inr extra
  · rintro (⟨ne,old⟩ | ⟨rfl,allowed⟩)
    · exact ⟨ne,Or.inl old⟩
    · exact ⟨different,Or.inr ⟨rfl,allowed⟩⟩

/-- An ordered exchange gains precisely when deleting its destination preserves
the old rank and the residual alternating search can use its released origin. -/
theorem gain_at_exit (t : L → Finset V) (x z : V) (allows : L → Prop)
    (closed : ∀ l, x ∉ t l) (different : x ≠ z)
    (a : Fin m ↪ L) (b : Fin m ↪ V) (ok : ∀ j, b j ∈ drop t z (a j))
    (maximum : rank (drop t z)=m) :
    rank t < rank (drop (releaseSite t x allows) z) ↔
      m=rank t ∧ ∃ l, Alternates (drop t z) a b l ∧ allows l := by
  rw [commute _ _ _ _ different]
  have noX (l) : x ∉ drop t z l := fun hx => closed l ((mem_drop _ _ _ _).mp hx).2
  have unused (j) : b j ≠ x := fun eq => noX (a j) (eq ▸ ok j)
  have criterion := useful_iff (drop t z) a b ok maximum x unused allows
  have hi := one_site_bound (drop t z) x allows noX
  have lo := (delete_bounds t z).2
  constructor
  · intro h
    exact ⟨by omega,criterion.mp (by omega)⟩
  · rintro ⟨same,hit⟩
    exact same ▸ criterion.mpr hit

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites
