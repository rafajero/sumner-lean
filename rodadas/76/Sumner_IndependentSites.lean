import Sumner_UsefulSites
import Sumner_OneSiteCycles

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites
open Finset MixedBrooms.Attachment.Graft
open scoped Classical
variable {L V : Type} [Fintype L]

/-- Deleting an unused column does not change which leaves an alternating search reaches
from the unmatched leaves of this particular matching. -/
theorem alternates_drop_iff (t : L → Finset V) (z : V) {m : ℕ}
    (a : Fin m ↪ L) (b : Fin m ↪ V) (unused : ∀ j, b j ≠ z) (l : L) :
    Alternates (drop t z) a b l ↔ Alternates t a b l := by
  constructor
  · intro hit
    induction hit with
    | root h => exact .root h
    | step _ j edge ih => exact .step ih j ((mem_drop _ _ _ _).mp edge).2
  · intro hit
    induction hit with
    | root h => exact .root h
    | step _ j edge ih => exact .step ih j ((mem_drop _ _ _ _).mpr ⟨unused j,edge⟩)

/-- The two rank tests both use the original board. In particular, the sets of useful
origins and dispensable destinations can be computed independently. -/
theorem gain_iff_independent (t : L → Finset V) (x z : V) (allows : L → Prop)
    (closed : ∀ l, x ∉ t l) (different : x ≠ z) :
    rank t < rank (drop (releaseSite t x allows) z) ↔
      rank t < rank (releaseSite t x allows) ∧ rank (drop t z) = rank t := by
  obtain ⟨a,b,ok⟩ := realizes (drop t z)
  have old (j) := ((mem_drop _ _ _ _).mp (ok j)).2
  have noZ (j) := ((mem_drop _ _ _ _).mp (ok j)).1
  have noX (j) : b j ≠ x := fun eq => closed (a j) (eq ▸ old j)
  have residual := gain_at_exit t x z allows closed different a b ok rfl
  have exposed : (∃ l, Alternates (drop t z) a b l ∧ allows l) ↔
      ∃ l, Alternates t a b l ∧ allows l := by
    simp only [alternates_drop_iff t z a b noZ]
  constructor
  · intro gain
    obtain ⟨same,hit⟩ := residual.mp gain
    have before := (useful_iff t a b old same.symm x noX allows).mpr (exposed.mp hit)
    exact ⟨same ▸ before,same⟩
  · rintro ⟨gain,same⟩
    have hit := (useful_iff t a b old same.symm x noX allows).mp (same.symm ▸ gain)
    exact residual.mpr ⟨same,exposed.mpr hit⟩

/-- On disjoint sets of occupied and free positions, the set of all improving pairs is
a Cartesian product. The leaf incidence can differ at each origin. -/
theorem improving_pairs (t : L → Finset V) (occupied freeSites : Set V)
    (allows : V → L → Prop) (separate : Disjoint occupied freeSites)
    (closed : ∀ x ∈ occupied, ∀ l, x ∉ t l) :
    {q : V × V | q.1 ∈ occupied ∧ q.2 ∈ freeSites ∧
      rank t < rank (drop (releaseSite t q.1 (allows q.1)) q.2)} =
    {x | x ∈ occupied ∧ rank t < rank (releaseSite t x (allows x))} ×ˢ
    {z | z ∈ freeSites ∧ rank (drop t z) = rank t} := by
  ext ⟨x,z⟩
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
  constructor
  · rintro ⟨hx,hz,h⟩
    have ne : x ≠ z := fun eq => Set.disjoint_left.mp separate hx (eq.symm ▸ hz)
    obtain ⟨good,keep⟩ := (gain_iff_independent t x z (allows x) (closed x hx) ne).mp h
    exact ⟨⟨hx,good⟩,hz,keep⟩
  · rintro ⟨⟨hx,good⟩,hz,keep⟩
    have ne : x ≠ z := fun eq => Set.disjoint_left.mp separate hx (eq.symm ▸ hz)
    exact ⟨hx,hz,(gain_iff_independent t x z (allows x) (closed x hx) ne).mpr ⟨good,keep⟩⟩

variable {H : Type} [Fintype H] [Fintype V] {f g : H ↪ V} {x z : V}

private theorem free_iff_out (i : H ↪ V) (v : V) : v ∈ free i ↔ v ∉ Set.range i := by
  simp only [mem_free,Set.mem_range,not_exists]

/-- Rewrite the actual labelled leaf board of any one-site rearrangement with fixed
leaf-parent images. The geometry of the intermediate moves is unrestricted. -/
theorem one_site_board (E : CycleCriterion.OneSite f g x z) (R : V → V → Prop)
    (p : L → H) (s : L → Bool) (parents : ∀ l, f (p l)=g (p l)) :
    board R p s g = drop (releaseSite (board R p s f) x
      (fun l => orient R (s l) (f (p l)) x)) z := by
  classical
  have ends := E.endpoints
  have ne : x ≠ z := fun eq => ends.1.2 (eq.symm ▸ ends.2.1)
  have available (v : V) : v ∈ free g ↔ v ≠ z ∧ (v ∈ free f ∨ v = x) := by
    rw [free_iff_out,free_iff_out]
    constructor
    · intro hv
      refine ⟨fun eq => hv (eq.symm ▸ ends.2.1),?_⟩
      by_cases h : v ∈ Set.range f
      · right
        show v ∈ ({x} : Set V)
        rw [← E.lost]
        exact ⟨h,hv⟩
      · exact Or.inl h
    · rintro ⟨hv,h | rfl⟩
      · intro inG
        apply hv
        show v ∈ ({z} : Set V)
        rw [← E.gained]
        exact ⟨inG,h⟩
      · exact ends.1.2
  funext l
  ext v
  rw [mem_drop,mem_releaseSite,board,board,mem_candidates,mem_candidates,available,← parents l]
  constructor
  · rintro ⟨⟨hz,old | rfl⟩,edge⟩
    · exact ⟨hz,Or.inl ⟨old,edge⟩⟩
    · exact ⟨hz,Or.inr ⟨rfl,edge⟩⟩
  · rintro ⟨hz,⟨old,edge⟩ | ⟨rfl,edge⟩⟩
    · exact ⟨⟨hz,Or.inl old⟩,edge⟩
    · exact ⟨⟨hz,Or.inr rfl⟩,edge⟩

theorem one_site_gain (E : CycleCriterion.OneSite f g x z) (R : V → V → Prop)
    (p : L → H) (s : L → Bool) (parents : ∀ l, f (p l)=g (p l)) :
    let t := board R p s f
    rank t < rank (board R p s g) ↔
      rank t < rank (releaseSite t x (fun l => orient R (s l) (f (p l)) x)) ∧
      rank (drop t z) = rank t := by
  dsimp only
  rw [one_site_board E R p s parents]
  apply gain_iff_independent
  · intro l h
    exact (free_iff_out _ _).mp ((mem_candidates _ _ _ _ _).mp h).1 E.endpoints.1.1
  · intro eq
    exact E.endpoints.1.2 (eq.symm ▸ E.endpoints.2.1)

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites
