import Sumner_TwoBlockRank
import Sumner_PathSlide

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.MixedParent
open Finset Blocks MixedBrooms.Attachment.Graft
open scoped Classical
variable {H L V : Type} [Fintype H] [Fintype L] [Fintype V]

noncomputable def group (p : L → H) (s : L → Bool) (q : H) (d : Bool) : Finset L :=
  univ.filter (fun l => p l = q ∧ s l = d)

noncomputable def other (t : L → Finset V) (p : L → H) (q : H) (l : L) : Finset V :=
  if p l = q then ∅ else t l

/-- The other leaves can be reassigned. Only three matching ranks are needed. -/
def Enough (a b k : ℕ) (O : L → Finset V) (A B U : Finset V) : Prop :=
  k ≤ a + b + rank O ∧ k ≤ A.card + b + rank (avoid O A) ∧
  k ≤ B.card + a + rank (avoid O B) ∧ k ≤ U.card

theorem partition (R : V → V → Prop) (ht : MixedBrooms.Tournament R)
    (U : Finset V) (z : V) (absent : z ∉ U) :
    Disjoint (candidates R U true z) (candidates R U false z) ∧
    candidates R U true z ∪ candidates R U false z = U := by
  classical
  constructor
  · apply disjoint_left.mpr
    intro v ha hb
    exact ((ht z v).mp ((mem_candidates _ _ _ _ _).mp ha).2).2 ((mem_candidates _ _ _ _ _).mp hb).2
  · ext v
    simp only [mem_union,mem_candidates,orient,if_true,Bool.false_eq_true,if_false]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hv
      by_cases h : R z v
      · exact Or.inl ⟨hv,h⟩
      · exact Or.inr ⟨hv,(ht v z).mpr ⟨fun e => absent (e ▸ hv),h⟩⟩

/-- Exact rank threshold at any placement, ignoring the two groups at q when
computing the three residual ranks. Both signs, including empty groups, are allowed. -/
theorem threshold (R : V → V → Prop) (ht : MixedBrooms.Tournament R)
    (p : L → H) (s : L → Bool) (g : H ↪ V) (q : H) (k : ℕ) :
    let U := free g
    k ≤ rank (board R p s g) ↔ Enough (group p s q true).card (group p s q false).card k
      (other (board R p s g) p q) (candidates R U true (g q)) (candidates R U false (g q)) U := by
  classical
  let P := group p s q true
  let M := group p s q false
  let t := board R p s g
  let A := candidates R (free g) true (g q)
  let B := candidates R (free g) false (g q)
  have part := partition R ht (free g) (g q) (fun h => (mem_free _ _).mp h q rfl)
  have grp (d) (l) : l ∈ group p s q d ↔ p l = q ∧ s l = d := by simp [group]
  have dis : Disjoint P M := disjoint_left.mpr (by
    intro l hp hm
    exact Bool.noConfusion (((grp true l).mp hp).2.symm.trans ((grp false l).mp hm).2))
  have block (d) (l) (h : l ∈ group p s q d) : t l = candidates R (free g) d (g q) := by
    obtain ⟨hp,hs⟩ := (grp d l).mp h
    simp only [t,board,hp,hs]
  have within (l) : t l ⊆ A ∪ B := by
    rw [show A ∪ B = free g from part.2]
    exact fun v hv => ((mem_candidates _ _ _ _ v).mp hv).1
  have rest : omit (omit t P) M = other t p q := by
    funext l
    by_cases h : p l = q <;> cases d : s l <;> simp [P,M,group,omit,other,h,d]
  have eq := two_blocks t P M A B dis part.1 (block true) (block false) within
  change rank t = _ at eq
  rw [rest,show A ∪ B = free g from part.2] at eq
  change k ≤ rank t ↔ Enough P.card M.card k (other t p q) A B (free g)
  unfold Enough
  rw [eq]
  omega

/-- With the hole at q, its other leaves' rows are precomputed once. Only
the candidate destination z must then be removed. -/
theorem other_close (G : Gap H V) (R : V → V → Prop) (p : L → H) (s : L → Bool)
    {z : V} (hz : z ∈ G.room) :
    other (board R p s (G.close z hz)) p G.hole = drop (other (G.options R p s) p G.hole) z := by
  classical
  funext l
  by_cases h : p l = G.hole
  · simp [other,h,drop]
  · ext v
    simp only [other,h,if_false,drop,mem_erase,board,Gap.options,mem_candidates,
      G.close_there z hz h,G.free_close hz]
    exact and_assoc

/-- A legal relocation gains enough capacity precisely when the three
residual matching tests and the site count permit an actual labelled extension. -/
theorem relocation_iff (G : Gap H V) (D : H → H → Prop) (R : V → V → Prop)
    (ht : MixedBrooms.Tournament R) (p : L → H) (s : L → Bool)
    (irr : ∀ i, ¬D i i) (good : G.Sound D R) {z : V} (legal : G.CanClose D R z) (k : ℕ) :
    let g := G.close z legal.1
    let U := free g
    (∃ idx : Fin k ↪ L, Extends D R (p ∘ idx) (s ∘ idx) g) ↔
      Enough (group p s G.hole true).card (group p s G.hole false).card k
        (drop (other (G.options R p s) p G.hole) z)
        (candidates R U true z) (candidates R U false z) U := by
  dsimp only
  rw [← partial_iff D R p s _ (G.close_edges D R irr good legal)]
  have test := threshold R ht p s (G.close z legal.1) G.hole k
  dsimp only at test
  rwa [other_close,G.close_here] at test

/-- At Sumner's exact order every legal placement has enough total free sites
for all leaves. The three rank inequalities are the remaining tests. -/
theorem total_at_sumner (g : H ↪ V) (n : ℕ) (hn : 2 ≤ n) (tree : n = Fintype.card H + Fintype.card L)
    (host : Fintype.card V = 2*n-2) : Fintype.card L ≤ (free g).card := by
  classical
  simp only [free,card_compl,card_map,card_univ,host]
  omega

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.MixedParent
