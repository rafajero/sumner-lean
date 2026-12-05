import Sumner_MixedParent

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.MixedParent
open Finset Blocks MixedBrooms.Attachment.Graft
open scoped Classical
variable {H L V : Type} [Fintype L]

private theorem private_rows (t : L → Finset V) (C : Finset L) (A : Finset V)
    (same : ∀ l ∈ C, t l = A) (separate : ∀ l, l ∉ C → Disjoint (t l) A)
    (enough : C.card ≤ A.card) : rank t = C.card + rank (omit t C) := by
  classical
  have eq : avoid (omit t C) A = omit t C := by
    funext l
    by_cases h : l ∈ C
    · simp [avoid,omit,h]
    · ext v
      simp only [avoid,omit,h,if_false,mem_sdiff]
      exact ⟨And.left,fun old => ⟨old,fun ha => disjoint_left.mp (separate l h) old ha⟩⟩
  rw [one_block t C A same,eq]
  omega

/-- Two private sets of sites can be filled while preserving the rank of an
arbitrary board on the remaining leaves and sites. -/
theorem reserved_blocks (t w : L → Finset V) (P M : Finset L) (A B : Finset V)
    (groups : Disjoint P M) (sides : Disjoint A B)
    (pos : ∀ l ∈ P, A ⊆ t l) (neg : ∀ l ∈ M, B ⊆ t l)
    (countA : P.card ≤ A.card) (countB : M.card ≤ B.card)
    (within : ∀ l, w l ⊆ t l) (empty : ∀ l ∈ P ∪ M, w l = ∅)
    (reserved : ∀ l, Disjoint (w l) (A ∪ B)) :
    P.card + M.card + rank w ≤ rank t := by
  classical
  let u (l : L) := if l ∈ P then A else if l ∈ M then B else w l
  have p (l) (hp : l ∈ P) : u l = A := by simp [u,hp]
  have m (l) (hm : l ∈ M) : omit u P l = B := by
    have off : l ∉ P := fun h => disjoint_left.mp groups h hm
    simp [omit,u,off,hm]
  have apartP (l) (hp : l ∉ P) : Disjoint (u l) A := by
    by_cases hm : l ∈ M
    · simpa [u,hp,hm] using sides.symm
    · simpa [u,hp,hm] using (reserved l).mono_right (subset_union_left A B)
  have apartM (l) (hm : l ∉ M) : Disjoint (omit u P l) B := by
    by_cases hp : l ∈ P
    · simp [omit,hp]
    · simpa [omit,u,hp,hm] using (reserved l).mono_right (subset_union_right A B)
  have rest : omit (omit u P) M = w := by
    funext l
    by_cases hp : l ∈ P
    · have ew := empty l (mem_union_left _ hp)
      by_cases hm : l ∈ M <;> simp [omit,hp,hm,ew]
    · by_cases hm : l ∈ M
      · simp [omit,hm,empty l (mem_union_right _ hm)]
      · simp [omit,u,hp,hm]
  have sub (l) : u l ⊆ t l := by
    by_cases hp : l ∈ P
    · simp only [u,hp,if_true]; exact pos l hp
    · by_cases hm : l ∈ M
      · simp only [u,hp,hm,if_false,if_true]; exact neg l hm
      · simpa [u,hp,hm] using within l
  obtain ⟨i,v,ok⟩ := realizes u
  have lo := (matches_iff t (rank u)).mp ⟨i,v,fun j => sub _ (ok j)⟩
  rw [private_rows u P A p apartP countA,private_rows (omit u P) M B m apartM countB,rest] at lo
  omega

/-- A set of legal destinations gives an actual placement. A matching of the
other leaves outside the whole set is retained, in addition to all leaves at
the moved parent. The set may be chosen after selecting the parent. -/
theorem exists_reserved [Fintype H] [Fintype V] (G : Gap H V) (D : H → H → Prop)
    (R : V → V → Prop) (ht : MixedBrooms.Tournament R) (p : L → H) (s : L → Bool)
    (irr : ∀ i, ¬D i i) (sound : G.Sound D R) (Z : Finset V)
    (legal : ∀ z ∈ Z, G.CanClose D R z)
    (size : 2*(group p s G.hole false).card - 1 + (2*(group p s G.hole true).card - 1) < Z.card) :
    let w := avoid (other (G.options R p s) p G.hole) Z
    let k := (group p s G.hole true).card + (group p s G.hole false).card + rank w
    ∃ z, ∃ hz : z ∈ Z, ∃ idx : Fin k ↪ L,
      Extends D R (p ∘ idx) (s ∘ idx) (G.close z (legal z hz).1) := by
  classical
  let P := group p s G.hole true
  let M := group p s G.hole false
  let w := avoid (other (G.options R p s) p G.hole) Z
  obtain ⟨z,hz,minus,plus⟩ := MixedBrooms.Attachment.degrees_on R ht Z M.card P.card size
  let g := G.close z (legal z hz).1
  let t := board R p s g
  let A := Z.filter (R z)
  let B := Z.filter (fun v => R v z)
  have grp (d) (l) : l ∈ group p s G.hole d ↔ p l = G.hole ∧ s l = d := by simp [group]
  have groups : Disjoint P M := disjoint_left.mpr (by
    intro l hp hm
    exact Bool.noConfusion (((grp true l).mp hp).2.symm.trans ((grp false l).mp hm).2))
  have freeZ (v) (h : v ∈ Z) (ne : v ≠ z) : v ∈ free g :=
    (G.free_close (legal z hz).1 v).mpr ⟨ne,(legal v h).1⟩
  have pos (l) (hl : l ∈ P) : A ⊆ t l := by
    intro v h
    obtain ⟨vz,edge⟩ := mem_filter.mp h
    obtain ⟨hp,hs⟩ := (grp true l).mp hl
    apply (mem_candidates _ _ _ _ _).mpr
    exact ⟨freeZ v vz ((ht z v).mp edge).1.symm,by simpa only [hs,hp,g,G.close_here] using edge⟩
  have neg (l) (hl : l ∈ M) : B ⊆ t l := by
    intro v h
    obtain ⟨vz,edge⟩ := mem_filter.mp h
    obtain ⟨hp,hs⟩ := (grp false l).mp hl
    apply (mem_candidates _ _ _ _ _).mpr
    exact ⟨freeZ v vz ((ht v z).mp edge).1,by simpa only [hs,hp,g,G.close_here] using edge⟩
  have within (l) : w l ⊆ t l := by
    intro v hv
    obtain ⟨old,out⟩ := mem_sdiff.mp hv
    have restored : v ∈ other t p G.hole l := by
      change v ∈ other (board R p s (G.close z (legal z hz).1)) p G.hole l
      rw [other_close,mem_drop]
      exact ⟨fun eq => out (eq ▸ hz),old⟩
    by_cases h : p l = G.hole
    · simp [other,h] at restored
    · simpa [other,h] using restored
  have empty (l) (h : l ∈ P ∪ M) : w l = ∅ := by
    have same : p l = G.hole := (mem_union.mp h).elim
      (fun hp => ((grp true l).mp hp).1) (fun hm => ((grp false l).mp hm).1)
    simp [w,avoid,other,same]
  have reserve (l) : Disjoint (w l) (A ∪ B) := by
    apply disjoint_left.mpr
    intro v hw h
    exact (mem_sdiff.mp hw).2 ((mem_union.mp h).elim (fun ha => (mem_filter.mp ha).1)
      (fun hb => (mem_filter.mp hb).1))
  have sides : Disjoint A B := disjoint_left.mpr (by
    intro v ha hb
    exact ((ht z v).mp (mem_filter.mp ha).2).2 (mem_filter.mp hb).2)
  have cap := reserved_blocks t w P M A B groups sides pos neg plus minus within empty reserve
  exact ⟨z,hz,(partial_iff D R p s g (G.close_edges D R irr sound (legal z hz)) _).mp cap⟩

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.MixedParent
