import Sumner_MixedParent

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.MixedParent
open Finset Blocks
open scoped Classical
variable {H L V : Type} [Fintype H] [Fintype L] [Fintype V]

/-- Saturating the matching rank is equivalent to an actual full embedding
of the labelled tree with this core. -/
theorem full_rank_iff (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (g : H ↪ V) (edges : ∀ i j, D i j → R (g i) (g j)) :
    Extends D R p s g ↔ Fintype.card L ≤ rank (board R p s g) := by
  classical
  rw [fixed_iff D R p s g edges]
  let t := board R p s g
  change (∀ J : Finset L, J.card ≤ (J.biUnion t).card) ↔ Fintype.card L ≤ rank t
  constructor
  · intro hall
    obtain ⟨v,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
    let e := (Fintype.equivFin L).symm.toEmbedding
    exact (matches_iff t _).mp ⟨e,e.trans ⟨v,inj⟩,fun j => ok (e j)⟩
  · intro enough J
    have ub := cover_bound t (univ \ J) (J.biUnion t) (by
      intro l outside v hv
      apply mem_biUnion.mpr
      have hl : l ∈ J := by by_contra h; exact outside (mem_sdiff.mpr ⟨mem_univ _,h⟩)
      exact ⟨l,hl,hv⟩)
    have sz := card_sdiff_add_card_eq_card (show J ⊆ univ from subset_univ _)
    rw [card_univ] at sz
    omega

/-- For complete embeddings at the exact Sumner order the fourth term in
the minimum is automatic. All remaining ranks use the other parents only. -/
theorem full_relocation_at_sumner (G : Gap H V) (D : H → H → Prop) (R : V → V → Prop)
    (ht : MixedBrooms.Tournament R) (p : L → H) (s : L → Bool)
    (irr : ∀ i, ¬D i i) (sound : G.Sound D R) {z : V} (legal : G.CanClose D R z)
    (n : ℕ) (hn : 2 ≤ n) (tree : n = Fintype.card H + Fintype.card L)
    (order : Fintype.card V = 2*n-2) :
    let g := G.close z legal.1
    let U := free g
    let O := drop (other (G.options R p s) p G.hole) z
    let a := (group p s G.hole true).card
    let b := (group p s G.hole false).card
    let A := candidates R U true z
    let B := candidates R U false z
    let k := Fintype.card L
    Extends D R p s g ↔ k ≤ a+b+rank O ∧ k ≤ A.card+b+rank (avoid O A) ∧
      k ≤ B.card+a+rank (avoid O B) := by
  dsimp only
  rw [full_rank_iff D R p s _ (G.close_edges D R irr sound legal)]
  have test := threshold R ht p s (G.close z legal.1) G.hole (Fintype.card L)
  dsimp only at test
  rw [other_close,G.close_here] at test
  have total := total_at_sumner (G.close z legal.1) n hn tree order
  simpa only [Enough,and_true,total] using test

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.MixedParent
