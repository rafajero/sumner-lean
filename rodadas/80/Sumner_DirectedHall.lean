import Sumner_AdaptiveFive

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectedHall
open Finset Blocks MixedParent MixedBrooms.Attachment.Graft
open scoped Classical

variable {H L V : Type} [Fintype H] [Fintype L] [Fintype V]

/-- Splitting a maximum matching across disjoint sets of forbidden columns. -/
theorem split_rank (t : L → Finset V) {A B : Finset V} (dis : Disjoint A B) :
    rank t ≤ rank (avoid t A) + rank (avoid t B) := by
  classical
  obtain ⟨X,Y,h,e⟩ := tight_cover (avoid t A)
  obtain ⟨X',Y',h',e'⟩ := tight_cover (avoid t B)
  have bound := cover_bound t (X ∪ X') (Y ∪ Y') (by
    intro l hl v hv
    have left := fun hx : l∈X => hl (mem_union_left _ hx)
    have right := fun hx : l∈X' => hl (mem_union_right _ hx)
    by_cases ha : v ∈ A
    · exact mem_union_right _ (h' l right (mem_sdiff.mpr ⟨hv,disjoint_left.mp dis ha⟩))
    · exact mem_union_left _ (h l left (mem_sdiff.mpr ⟨hv,ha⟩)))
  have := card_union_le X X'
  have := card_union_le Y Y'
  omega

/-- When the total and residual capacities suffice, failure has a unique sign. -/
theorem failure_iff (a b k : ℕ) (O : L → Finset V) (A B U : Finset V)
    (dis : Disjoint A B) (part : A ∪ B = U) (otherCap : k ≤ a+b+rank O)
    (space : k ≤ U.card) :
    let out := A.card+b+rank (avoid O A)
    let inn := B.card+a+rank (avoid O B)
    ¬ Enough a b k O A B U ↔ (out<k ∧ k≤inn) ∨ (inn<k ∧ k≤out) := by
  dsimp only
  have hs := split_rank O dis
  have hu : U.card = A.card+B.card := part ▸ card_union_of_disjoint dis
  unfold Enough
  omega

/-- For a legal core, the sign diagnosis is equivalent to failing to place k actual leaves. -/
theorem extension_failure (D : H → H → Prop) (R : V → V → Prop)
    (ht : MixedBrooms.Tournament R) (p : L → H) (s : L → Bool) (q : H) (g : H ↪ V)
    (edges : ∀ i j, D i j → R (g i) (g j)) (k : ℕ) :
    let U := free g
    let A := candidates R U true (g q)
    let B := candidates R U false (g q)
    let a := (group p s q true).card
    let b := (group p s q false).card
    let O := other (board R p s g) p q
    let out := A.card+b+rank (avoid O A)
    let inn := B.card+a+rank (avoid O B)
    k ≤ a+b+rank O → k ≤ U.card →
    ((¬ (∃ idx : Fin k ↪ L, Extends D R (p ∘ idx) (s ∘ idx) g)) ↔
      (out<k ∧ k≤inn) ∨ (inn<k ∧ k≤out)) := by
  dsimp only
  intro has space
  have test := threshold R ht p s g q k
  dsimp only at test
  rw [← partial_iff D R p s g edges k, test]
  have part := partition R ht (free g) (g q) (fun h => (mem_free _ _).mp h q rfl)
  exact failure_iff _ _ _ _ _ _ _ part.1 part.2 has space

/-- Free intermediates avoid both endpoints since a tournament is irreflexive. -/
noncomputable def middle (R : V → V → Prop) (Q : Finset V) (w z : V) :=
  Q.filter (fun v => R w v ∧ R v z)

/-- All sites except the two endpoints are counted by the two tests or by the middle. -/
theorem room_cover (G : Gap H V) (R : V → V → Prop) (ht : MixedBrooms.Tournament R)
    {z w : V} (hz : z ∈ G.room) (hw : w ∈ G.room) :
    let A := candidates R (free (G.close z hz)) true z
    let B := candidates R (free (G.close w hw)) false w
    G.room.card ≤ A.card+B.card+(middle R G.room w z).card+2 := by
  classical
  let A := candidates R (free (G.close z hz)) true z
  let B := candidates R (free (G.close w hw)) false w
  let M := middle R G.room w z
  have bound : G.room ⊆ insert z (insert w ((A ∪ B) ∪ M)) := by
    intro v hv
    by_cases vz : v=z
    · exact vz ▸ mem_insert_self _ _
    by_cases vw : v=w
    · exact mem_insert_of_mem (vw ▸ mem_insert_self _ _)
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    by_cases out : R z v
    · exact mem_union_left _ (mem_union_left _ ((mem_candidates _ _ _ _ _).mpr
        ⟨(G.free_close hz v).mpr ⟨vz,hv⟩,out⟩))
    by_cases inn : R v w
    · exact mem_union_left _ (mem_union_right _ ((mem_candidates _ _ _ _ _).mpr
        ⟨(G.free_close hw v).mpr ⟨vw,hv⟩,inn⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hv,(ht w v).mpr ⟨Ne.symm vw,inn⟩,(ht v z).mpr ⟨vz,out⟩⟩)
  have := card_le_card bound
  have := card_insert_le z (insert w ((A ∪ B) ∪ M))
  have := card_insert_le w ((A ∪ B) ∪ M)
  have := card_union_le (A ∪ B) M
  have := card_union_le A B
  change G.room.card ≤ A.card+B.card+M.card+2
  omega

/-- Opposite strict failures at Sumner order, including both residual ranks and all strict-failure slack. -/
theorem opposite_bound (G : Gap H V) (R : V → V → Prop) (ht : MixedBrooms.Tournament R)
    (p : L → H) (s : L → Bool) {z w : V} (hz : z ∈ G.room) (hw : w ∈ G.room)
    (n k : ℕ) (tree : n = Fintype.card H + Fintype.card L)
    (order : Fintype.card V = 2*n-2) (target : k≤Fintype.card L) :
    let A := candidates R (free (G.close z hz)) true z
    let B := candidates R (free (G.close w hw)) false w
    let a := (group p s G.hole true).card
    let b := (group p s G.hole false).card
    let O := other (G.options R p s) p G.hole
    let rz := rank (avoid (drop O z) A)
    let rw := rank (avoid (drop O w) B)
    A.card+b+rz<k → B.card+a+rw<k →
      Fintype.card H+a+b+2*(Fintype.card L-k)+rz+rw +
        (k-1-(A.card+b+rz))+(k-1-(B.card+a+rw)) ≤ (middle R G.room w z).card+1 := by
  classical
  dsimp only
  intro out inn
  have all := room_cover G R ht hz hw
  dsimp only at all
  have eq : insert z (free (G.close z hz)) = G.room := by
    ext v
    simp only [mem_insert,G.free_close]
    by_cases e : v=z <;> simp_all
  have absent : z ∉ free (G.close z hz) := fun h => ((G.free_close hz z).mp h).1 rfl
  have room := congrArg card eq
  rw [card_insert_of_not_mem absent,free,card_compl,card_map,card_univ,order] at room
  omega

/-- A board misses k precisely when a Hall subset exceeds the allowed deficiency. -/
theorem deficiency_iff (t : L → Finset V) (k : ℕ) :
    rank t < k ↔ ∃ J : Finset L, (J.biUnion t).card + Fintype.card L < J.card+k := by
  classical
  constructor
  · intro small
    obtain ⟨X,Y,cov,cost⟩ := tight_cover t
    let J := univ \ X
    have sub : J.biUnion t ⊆ Y := by
      intro v hv
      obtain ⟨l,hl,edge⟩ := mem_biUnion.mp hv
      exact cov l (mem_sdiff.mp hl).2 edge
    have b := card_le_card sub
    have h : J.card+X.card=Fintype.card L := by
      simpa only [J,card_univ] using card_sdiff_add_card_eq_card (subset_univ X)
    exact ⟨J,by omega⟩
  · rintro ⟨J,h⟩
    have b := cover_bound t (univ \ J) (J.biUnion t) (by
      intro l outside v hv
      by_cases hj : l∈J
      · exact mem_biUnion.mpr ⟨l,hj,hv⟩
      · exact False.elim (outside (mem_sdiff.mpr ⟨mem_univ _,hj⟩)))
    have c := card_sdiff_add_card_eq_card (subset_univ J)
    rw [card_univ] at c
    omega

/-- A deficient rowwise envelope is a sufficient condition for a common Hall witness. -/
theorem common_of_envelope {I : Type} (t : I → L → Finset V) (u : L → Finset V)
    (sub : ∀ i l, t i l ⊆ u l) (k : ℕ) (small : rank u < k) :
    ∃ J : Finset L, ∀ i, (J.biUnion (t i)).card + Fintype.card L < J.card+k := by
  classical
  obtain ⟨J,h⟩ := (deficiency_iff u k).mp small
  refine ⟨J,fun i => ?_⟩
  have b : J.biUnion (t i) ⊆ J.biUnion u := by
    intro v hv
    obtain ⟨l,hl,edge⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨l,hl,sub i l edge⟩
  have := card_le_card b
  omega

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectedHall
