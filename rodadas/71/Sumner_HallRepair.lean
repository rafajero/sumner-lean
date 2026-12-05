import Sumner_LeafHall

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall
open Finset MixedBrooms MixedBrooms.Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels SinkExtension
open scoped Classical

abbrev Parent {H : Type} (a b : H) {d e : ℕ} : Fin d ⊕ Fin e → H :=
  Sum.elim (fun _ => a) (fun _ => b)

abbrev Sign (s t : Bool) {d e : ℕ} : Fin d ⊕ Fin e → Bool :=
  Sum.elim (fun _ => s) (fun _ => t)

/-- Place the two labelled groups in disjoint prescribed sets, retaining the core. -/
theorem attach_two {H V : Type} [Fintype H] [Fintype V]
    (D : H → H → Prop) (R : V → V → Prop) (a b : H) (s t : Bool)
    (f : H ↪ V) (body : ∀ i j, D i j → R (f i) (f j))
    (L Q : Finset V) {d e : ℕ} (cL : L.card = d) (cQ : Q.card = e)
    (left : L ⊆ candidates R (free f) s (f a))
    (right : Q ⊆ candidates R (free f) t (f b)) (sep : Disjoint L Q) :
    ∃ g : H ⊕ (Fin d ⊕ Fin e) ↪ V, (∀ i, g (.inl i) = f i) ∧
      (∀ u v, WithLeaves D (Parent a b) (Sign s t) u v → R (g u) (g v)) ∧
      (∀ i, g (.inr (.inl i)) ∈ L) ∧ ∀ j, g (.inr (.inr j)) ∈ Q := by
  classical
  let l := labels L cL
  let q := labels Q cQ
  have hl i := (mem_candidates _ _ _ _ _).mp (left (labels_mem L cL i))
  have hq j := (mem_candidates _ _ _ _ _).mp (right (labels_mem Q cQ j))
  let both := combine l q (by
    intro i j eq
    exact disjoint_left.mp sep (labels_mem L cL i) (eq ▸ labels_mem Q cQ j))
  let g := combine f both (by
    rintro i (j|j)
    · exact (mem_free _ _).mp (hl j).1 i
    · exact (mem_free _ _).mp (hq j).1 i)
  refine ⟨g,fun _ => rfl,?_,labels_mem L cL,labels_mem Q cQ⟩
  rintro (u|i) (v|j) h
  · exact body u v h
  · cases j with
    | inl j => obtain ⟨rfl,dir⟩ := h; cases dir; exact (hl j).2
    | inr j => obtain ⟨rfl,dir⟩ := h; cases dir; exact (hq j).2
  · cases i with
    | inl i => obtain ⟨rfl,dir⟩ := h; cases dir; exact (hl i).2
    | inr i => obtain ⟨rfl,dir⟩ := h; cases dir; exact (hq i).2
  · exact h.elim

/-- Background edges incident with a must allow replacement by z. -/
def Compatible {H V : Type} (D : H → H → Prop) (R : V → V → Prop)
    (f : H ↪ V) (a : H) (z : V) : Prop :=
  (∀ j, D a j → R z (f j)) ∧ (∀ i, D i a → R (f i) z)

/-- When the other group already has a chosen set Q, the repair preserves
that entire set. Frozen leaves of any other parents can be part of H. -/
def Repairs {H V : Type} (D : H → H → Prop) (R : V → V → Prop)
    (f : H ↪ V) (a b : H) (s t : Bool) (d e : ℕ) (Q : Finset V) : Prop :=
  ∃ g : H ⊕ (Fin d ⊕ Fin e) ↪ V,
    (∀ i, i ≠ a → g (.inl i) = f i) ∧ g (.inl a) ≠ f a ∧
    (∀ u v, WithLeaves D (Parent a b) (Sign s t) u v → R (g u) (g v)) ∧
    ∀ j, g (.inr (.inr j)) ∈ Q

/-- A compatible pool of size max(1,2(d-1)) suffices.  The new parent uses
the vacated site as one leaf and d-1 neighbours inside the pool. -/
theorem repair_pool {H V : Type} [Fintype H] [Fintype V]
    (D : H → H → Prop) (R : V → V → Prop) (ht : Tournament R)
    (f : H ↪ V) (body : ∀ i j, D i j → R (f i) (f j))
    (a b : H) (ab : a ≠ b) (s t : Bool) (d e : ℕ) (pos : 0 < d)
    (P Q : Finset V) (cQ : Q.card = e) (right : Q ⊆ candidates R (free f) t (f b))
    (sep : Disjoint P Q) (spare : P ⊆ free f)
    (old : ∀ z ∈ P, orient R s z (f a)) (fits : ∀ z ∈ P, Compatible D R f a z)
    (enough : max 1 (2*(d-1)) ≤ P.card) : Repairs D R f a b s t d e Q := by
  classical
  obtain ⟨z,zP,_,hz⟩ := Attachment.degrees_on (orient R s) (orient_law ht s) P 0 (d-1)
    (by omega)
  obtain ⟨T,sub,cT⟩ := le_card_iff_exists_subset_card.mp hz
  have tP {y} (hy : y ∈ T) : y ∈ P := (mem_filter.mp (sub hy)).1
  have tArc {y} (hy : y ∈ T) : orient R s z y := (mem_filter.mp (sub hy)).2
  have zfree := (mem_free _ _).mp (spare zP)
  let f' := f.trans (Equiv.swap (f a) z).toEmbedding
  have moved : f' a = z := Equiv.swap_apply_left _ _
  have kept {i} (hi : i ≠ a) : f' i = f i :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hi (f.injective h)) (zfree i)
  have body' i j (ij : D i j) : R (f' i) (f' j) := by
    by_cases ia : i = a
    · subst i
      have ja : j ≠ a := fun eq => ((ht _ _).mp (body a j ij)).1 (congrArg f eq.symm)
      rw [moved,kept ja]
      exact (fits z zP).1 j ij
    · by_cases ja : j = a
      · subst j; rw [kept ia,moved]; exact (fits z zP).2 i ij
      · rw [kept ia,kept ja]; exact body i j ij
  have fresh {y} (hy : y ∈ free f) (yz : y ≠ z) : y ∈ free f' := by
    apply (mem_free _ _).mpr
    intro i
    by_cases hi : i = a
    · subst i; rw [moved]; exact yz.symm
    · rw [kept hi]; exact (mem_free _ _).mp hy i
  have vacated : f a ∈ free f' := by
    apply (mem_free _ _).mpr
    intro i
    by_cases hi : i = a
    · subst i; rw [moved]; exact (zfree a).symm
    · rw [kept hi]; exact fun eq => hi (f.injective eq)
  have oldNotT : f a ∉ T := fun hx => (mem_free _ _).mp (spare (tP hx)) a rfl
  have cL : (insert (f a) T).card = d := by rw [card_insert_of_not_mem oldNotT,cT]; omega
  have L_ok : insert (f a) T ⊆ candidates R (free f') s (f' a) := by
    intro y hy
    rw [moved,mem_candidates]
    rcases mem_insert.mp hy with rfl|hy
    · exact ⟨vacated,old z zP⟩
    · exact ⟨fresh (spare (tP hy)) (((orient_law ht s _ _).mp (tArc hy)).1.symm),tArc hy⟩
  have Q_ok : Q ⊆ candidates R (free f') t (f' b) := by
    intro y hy
    obtain ⟨yu,ar⟩ := (mem_candidates _ _ _ _ _).mp (right hy)
    rw [kept ab.symm,mem_candidates]
    exact ⟨fresh yu (fun eq => disjoint_left.mp sep zP (eq ▸ hy)),ar⟩
  have disj : Disjoint (insert (f a) T) Q := by
    apply disjoint_left.mpr
    intro y hy hq
    rcases mem_insert.mp hy with rfl|hy
    · exact (mem_free _ _).mp ((mem_candidates _ _ _ _ _).mp (right hq)).1 a rfl
    · exact disjoint_left.mp sep (tP hy) hq
  obtain ⟨g,fixes,edges,_,preserveQ⟩ := attach_two D R a b s t f' body' _ Q cL cQ L_ok Q_ok disj
  exact ⟨g,fun i hi => (fixes i).trans (kept hi),by rw [fixes,moved]; exact (zfree a).symm,
    edges,preserveQ⟩

/-- At Sumner's order, a joint deficiency at a terminal parent can be
repaired whenever the b-to-a edge has the opposite sign from b's leaf group.
No condition is required on the polarity of a's leaves. -/
theorem terminal_hall_repair {H V : Type} [Fintype H] [Fintype V]
    (D : H → H → Prop) (R : V → V → Prop) (ht : Tournament R)
    (f : H ↪ V) (body : ∀ i j, D i j → R (f i) (f j))
    (a b : H) (ab : a ≠ b) (s t : Bool) (d e n : ℕ) (pos : 0 < d)
    (outA : ∀ j, D a j → j = b ∧ t = true) (inA : ∀ i, D i a → i = b ∧ t = false)
    (order : 2 ≤ n) (small : 2*d ≤ n+1) (room : n + (d+e) ≤ (free f).card+2)
    (joint : (candidates R (free f) s (f a) ∪ candidates R (free f) t (f b)).card < d+e)
    (Q : Finset V) (cQ : Q.card = e) (right : Q ⊆ candidates R (free f) t (f b)) :
    Repairs D R f a b s t d e Q := by
  classical
  let A := candidates R (free f) s (f a)
  let B := candidates R (free f) t (f b)
  let P := free f \ (A ∪ B)
  have sub : A ∪ B ⊆ free f := union_subset (filter_subset _ _) (filter_subset _ _)
  have bound := missed_size (free f) (A ∪ B) n (d+e) (d+e) sub (by omega) room joint le_rfl
  have spare : P ⊆ free f := sdiff_subset _ _
  have reverseEdge (u : H) (v : Bool) (z : V) (hz : z ∈ free f)
      (miss : z ∉ candidates R (free f) v (f u)) : orient R v z (f u) :=
    ((orient_law ht v) _ _).mpr ⟨((mem_free _ _).mp hz u).symm,
      fun edge => miss ((mem_candidates _ _ _ _ _).mpr ⟨hz,edge⟩)⟩
  have misses {z} (hz : z ∈ P) : z ∉ A ∧ z ∉ B := by
    simpa only [mem_union,not_or] using (mem_sdiff.mp hz).2
  apply repair_pool D R ht f body a b ab s t d e pos P Q cQ right
  · exact disjoint_left.mpr (fun _ hz hq => (misses hz).2 (right hq))
  · exact spare
  · exact fun z hz => reverseEdge a s z (spare hz) (misses hz).1
  · intro z hz
    have edge := reverseEdge b t z (spare hz) (misses hz).2
    constructor
    · intro j h; obtain ⟨rfl,dir⟩ := outA j h; cases dir; exact edge
    · intro i h; obtain ⟨rfl,dir⟩ := inA i h; cases dir; exact edge
  · change max 1 (2*(d-1)) ≤ (free f \ (A ∪ B)).card
    omega

/-- Direct specialization to a tournament with at least 2n-2 vertices.
The background may include any other leaves already placed. -/
theorem at_sumner_order {H V : Type} [Fintype H] [Fintype V]
    (D : H → H → Prop) (R : V → V → Prop) (ht : Tournament R)
    (f : H ↪ V) (body : ∀ i j, D i j → R (f i) (f j))
    (a b : H) (ab : a ≠ b) (s t : Bool) (d e n : ℕ) (pos : 0 < d)
    (outA : ∀ j, D a j → j = b ∧ t = true) (inA : ∀ i, D i a → i = b ∧ t = false)
    (order : 2 ≤ n) (small : 2*d ≤ n+1) (size : Fintype.card H + d + e ≤ n)
    (hostOrder : 2*n-2 ≤ Fintype.card V)
    (joint : (candidates R (free f) s (f a) ∪ candidates R (free f) t (f b)).card < d+e)
    (Q : Finset V) (cQ : Q.card = e) (right : Q ⊆ candidates R (free f) t (f b)) :
    Repairs D R f a b s t d e Q := by
  classical
  apply terminal_hall_repair D R ht f body a b ab s t d e n pos outA inA order small _ joint Q cQ right
  simp only [free,card_compl,card_map,card_univ]
  omega

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall
