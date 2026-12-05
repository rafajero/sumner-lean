import Sumner_HallRepair

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall
open Finset MixedBrooms MixedBrooms.Attachment.Graft
open scoped Classical

/-- If b moves to z, only its links to vertices other than a stay fixed. -/
def CompatibleOff {H V : Type} (D : H → H → Prop) (R : V → V → Prop)
    (f : H ↪ V) (b a : H) (z : V) : Prop :=
  (∀ j, j ≠ a → D b j → R z (f j)) ∧ (∀ i, i ≠ a → D i b → R (f i) z)

/-- Move a to the former b and b into the pool. The original b-to-a arc
has the same orientation t as b's leaves, and a's leaves have orientation !t.
Only 2*e compatible candidates are needed when e>0; the rest of the pool
need not satisfy any of b's links to the fixed background. -/
theorem two_parent_repair {H V : Type} [Fintype H] [Fintype V]
    (D : H → H → Prop) (R : V → V → Prop) (ht : Tournament R)
    (f : H ↪ V) (body : ∀ i j, D i j → R (f i) (f j))
    (a b : H) (ab : a ≠ b) (t : Bool) (d e : ℕ)
    (outA : ∀ j, D a j → j = b ∧ t = false) (inA : ∀ i, D i a → i = b ∧ t = true)
    (Z P : Finset V) (spare : Z ⊆ free f) (missB : ∀ z ∈ Z, ¬orient R t (f b) z)
    (inside : P ⊆ Z) (fits : ∀ z ∈ P, CompatibleOff D R f b a z)
    (many : max 1 (2*e) ≤ P.card) (room : d+e+1 ≤ Z.card) :
    ∃ g : H ⊕ (Fin d ⊕ Fin e) ↪ V,
      (∀ i, i ≠ a → i ≠ b → g (.inl i) = f i) ∧
      g (.inl a) = f b ∧ g (.inl b) ∈ P ∧
      ∀ u v, WithLeaves D (Parent a b) (Sign (!t) t) u v → R (g u) (g v) := by
  classical
  obtain ⟨z,zP,_,degree⟩ := Attachment.degrees_on (orient R t) (orient_law ht t) P 0 e (by omega)
  obtain ⟨Q,sub,cQ⟩ := le_card_iff_exists_subset_card.mp degree
  have qP {v} (hv : v ∈ Q) : v ∈ P := (mem_filter.mp (sub hv)).1
  have qEdge {v} (hv : v ∈ Q) : orient R t z v := (mem_filter.mp (sub hv)).2
  have nz : z ∉ Q := fun h => ((orient_law ht t _ _).mp (qEdge h)).1 rfl
  have iz : insert z Q ⊆ Z := insert_subset (inside zP) (fun _ h => inside (qP h))
  have leftRoom : d ≤ (Z \ insert z Q).card := by
    rw [card_sdiff iz,card_insert_of_not_mem nz,cQ]; omega
  obtain ⟨L,ls,cL⟩ := le_card_iff_exists_subset_card.mp leftRoom
  have opp {v} (hv : v ∈ Z) : orient R t v (f b) :=
    ((orient_law ht t) _ _).mpr ⟨((mem_free _ _).mp (spare hv) b).symm,missB v hv⟩
  have newLink := opp (inside zP)
  have zfree := (mem_free _ _).mp (spare (inside zP))
  let f' := (f.trans (Equiv.swap (f a) z).toEmbedding).trans (Equiv.swap (f b) z).toEmbedding
  have movedA : f' a = f b := by
    change Equiv.swap (f b) z (Equiv.swap (f a) z (f a)) = f b
    rw [Equiv.swap_apply_left,Equiv.swap_apply_right]
  have movedB : f' b = z := by
    change Equiv.swap (f b) z (Equiv.swap (f a) z (f b)) = z
    rw [Equiv.swap_apply_of_ne_of_ne (fun eq => ab (f.injective eq).symm) (zfree b),Equiv.swap_apply_left]
  have kept {i} (ia : i ≠ a) (ib : i ≠ b) : f' i = f i := by
    change Equiv.swap (f b) z (Equiv.swap (f a) z (f i)) = f i
    rw [Equiv.swap_apply_of_ne_of_ne (fun eq => ia (f.injective eq)) (zfree i),
      Equiv.swap_apply_of_ne_of_ne (fun eq => ib (f.injective eq)) (zfree i)]
  have edges i j (ij : D i j) : R (f' i) (f' j) := by
    have ne : i ≠ j := fun eq => ((ht _ _).mp (body i j ij)).1 (congrArg f eq)
    by_cases ia : i = a
    · subst i; obtain ⟨rfl,dir⟩ := outA j ij; rw [movedA,movedB]; cases dir; exact newLink
    by_cases ja : j = a
    · subst j; obtain ⟨rfl,dir⟩ := inA i ij; rw [movedB,movedA]; cases dir; exact newLink
    by_cases ib : i = b
    · subst i; rw [movedB,kept ja ne.symm]; exact (fits z zP).1 j ja ij
    by_cases jb : j = b
    · subst j; rw [kept ia ib,movedB]; exact (fits z zP).2 i ia ij
    rw [kept ia ib,kept ja jb]; exact body i j ij
  have fresh {v} (vZ : v ∈ Z) (vz : v ≠ z) : v ∈ free f' := by
    apply (mem_free _ _).mpr
    intro i
    have h := (mem_free _ _).mp (spare vZ)
    by_cases ia : i = a
    · subst i; rw [movedA]; exact h b
    by_cases ib : i = b
    · subst i; rw [movedB]; exact vz.symm
    rw [kept ia ib]; exact h i
  have L_ok : L ⊆ candidates R (free f') (!t) (f' a) := by
    intro v hv
    obtain ⟨vZ,freeV⟩ := mem_sdiff.mp (ls hv)
    have edge := opp vZ
    rw [mem_candidates,movedA]
    refine ⟨fresh vZ (fun eq => freeV (mem_insert.mpr (Or.inl eq))),?_⟩
    cases t <;> exact edge
  have Q_ok : Q ⊆ candidates R (free f') t (f' b) := by
    intro v hv
    rw [mem_candidates,movedB]
    exact ⟨fresh (inside (qP hv)) (fun eq => nz (eq ▸ hv)),qEdge hv⟩
  have disj : Disjoint L Q := disjoint_left.mpr (fun _ hv hq =>
    (mem_sdiff.mp (ls hv)).2 (mem_insert_of_mem hq))
  obtain ⟨g,fixes,arcs,_,_⟩ := attach_two D R a b (!t) t f' edges L Q cL cQ L_ok Q_ok disj
  exact ⟨g,fun i ia ib => (fixes i).trans (kept ia ib),(fixes a).trans movedA,
    by rw [fixes,movedB]; exact zP,arcs⟩

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall
