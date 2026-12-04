import Sumner_LabelledStars

namespace SumnerLocal.ThreeArmBounds.StarPacking
open Finset MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped BigOperators Classical

variable {V : Type} [Fintype V]

/-- A sink, a final star center, and an optional reserved leaf. -/
structure Anchor (R : V → V → Prop) (t : ℕ) (outward leafMarked : Bool) (x c a : V) : Prop where
  different : c≠x
  predecessors : t≤(nb (rev R) x).card
  leaves : t-1≤((nb (orient R outward) c).erase x).card
  centerMark : leafMarked=false → R c x
  leafMark : leafMarked=true → orient R outward c a ∧ R a x

private theorem intersection (A B : Finset V) (x : V) (ax : x∉A) (bx : x∉B)
    (size : Fintype.card V≤A.card+B.card) : ∃ a, a∈A ∧ a∈B := by
  classical
  have below : A∪B⊆univ.erase x := by
    intro z hz; apply mem_erase.mpr; refine ⟨?_,mem_univ _⟩
    rintro rfl; exact (mem_union.mp hz).elim ax bx
  have h := card_le_card below
  rw [card_erase_of_mem (mem_univ _),card_univ] at h
  have positive : 0<Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have count := card_union_add_card_inter A B
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(A∩B).card by omega)
  exact ⟨a,mem_inter.mp ha⟩

/-- If the maximum indegree in an even tournament does not exceed the half,
at least two vertices attain the half (for at least four vertices). -/
theorem two_high (R : V → V → Prop) (ht : Tournament R) (t : ℕ) (large : 2≤t)
    (size : Fintype.card V=2*t) (cap : ∀ z,(nb R z).card≤t) :
    ∃ u v, R u v ∧ t≤(nb R u).card ∧ t≤(nb R v).card := by
  classical
  obtain ⟨u,_,_,du⟩ := Attachment.degrees_on R ht univ 0 t (by rw [card_univ,size]; omega)
  change t≤(nb R u).card at du
  let S := (univ : Finset V).erase u
  have cs : S.card=2*(t-1)+1 := by simp [S,size]; omega
  by_cases ex : ∃ v∈S,t≤(nb R v).card
  · obtain ⟨v,hv,dv⟩ := ex
    by_cases uv : R u v
    · exact ⟨u,v,uv,du,dv⟩
    · exact ⟨v,u,(ht _ _).mpr ⟨(mem_erase.mp hv).1,uv⟩,dv,du⟩
  have upper (v) (hv : v∈S) : (nb R v).card≤t-1 := by
    by_contra! hg; exact ex ⟨v,hv,by omega⟩
  have inside := regular_of_cap R ht S (t-1) cs (fun v hv =>
    (card_le_card (show S.filter (R v) ⊆ nb R v from fun z hz =>
      (mem_nb _ _ _).mpr (mem_filter.mp hz).2)).trans (upper v hv))
  have tail := RootDegrees.degree_total R ht u
  have cu := cap u
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<(nb (rev R) u).card by omega)
  have vu : R v u := (mem_nb (rev R) _ _).mp hv
  have vs : v∈S := mem_erase.mpr ⟨((ht _ _).mp vu).1,mem_univ _⟩
  have h₁ := inside v vs
  have h₂ := upper v vs
  have fresh : u∉S.filter (R v) := fun m => (not_mem_erase u _) (mem_filter.mp m).1
  have sub : insert u (S.filter (R v))⊆nb R v := insert_subset
    ((mem_nb _ _ _).mpr vu) (fun z hz => (mem_nb _ _ _).mpr (mem_filter.mp hz).2)
  have count := card_le_card sub
  rw [card_insert_of_not_mem fresh] at count
  change (S.filter (R v)).card=t-1 at h₁
  omega

private theorem cross (R : V → V → Prop) (ht : Tournament R) (t : ℕ)
    (size : Fintype.card V=2*t) (X : Finset V) (positive : X.Nonempty)
    (high : ∀ x∈X,t≤(nb (rev R) x).card) : ∃ c∉X,∃ x∈X,R c x := by
  classical
  by_contra fail
  have lower (x) (hx : x∈X) : t≤(X.filter (fun c => R c x)).card := by
    apply (high _ hx).trans
    apply card_le_card
    intro c hc
    have cx : R c x := (mem_nb (rev R) _ _).mp hc
    exact mem_filter.mpr ⟨by by_contra absent; exact fail ⟨c,absent,x,hx,cx⟩,cx⟩
  have sum := sum_le_sum lower
  simp only [sum_const,Nat.nsmul_eq_mul] at sum
  have count := Pivot.internal_count (rev R) (tournament_reverse ht) X
  have lo : 2*(X.card*t) ≤ X.card*(X.card-1) := (Nat.mul_le_mul_left 2 sum).trans_eq count
  have xpos := card_pos.mpr positive
  have cap := card_le_univ X
  have strict := Nat.mul_lt_mul_of_pos_left (show X.card-1<2*t by omega) xpos
  rw [show X.card*(2*t)=2*(X.card*t) by ac_rfl] at strict
  omega

/-- Either the whole forest has an extra predecessor, or the last marked
star has a reserved center and, when needed, a reserved leaf. -/
theorem anchors (R : V → V → Prop) (ht : Tournament R) (t : ℕ) (large : 2≤t)
    (size : Fintype.card V=2*t) (b m : Bool) :
    (∃ x,t+1≤(nb (rev R) x).card) ∨ ∃ x c a, Anchor R t b m x c a := by
  classical
  by_cases extra : ∃ x,t+1≤(nb (rev R) x).card
  · exact Or.inl extra
  right
  have cap (z) : (nb (rev R) z).card≤t := by by_contra! h; exact extra ⟨z,h⟩
  obtain ⟨x,p,px,dx,dp⟩ := two_high (rev R) (tournament_reverse ht) t large size cap
  change R p x at px
  have pp := ((ht _ _).mp px)
  have del (S : Finset V) (z : V) (h : t≤S.card) : t-1≤(S.erase z).card :=
    (Nat.sub_le_sub_right h 1).trans (pred_card_le_card_erase)
  have ir (z) : ¬R z z := fun h => ((ht _ _).mp h).1 rfl
  cases b with
  | false =>
    obtain ⟨a,ap,ax⟩ := intersection (nb (rev R) p) (nb (rev R) x) x
      (fun h => pp.2 ((mem_nb (rev R) _ _).mp h)) (fun h => ir x ((mem_nb (rev R) _ _).mp h)) (by omega)
    exact ⟨x,p,a,pp.1,dx,del _ _ dp,fun _ => px,fun _ =>
      ⟨(mem_nb (rev R) _ _).mp ap,(mem_nb (rev R) _ _).mp ax⟩⟩
  | true =>
    let X := univ.filter (fun z => t≤(nb (rev R) z).card)
    have memX (z) : z∈X ↔ t≤(nb (rev R) z).card := by simp [X]
    have winner (z) (hz : z∉X) : t≤(nb R z).card := by
      have nz : ¬t≤(nb (rev R) z).card := fun h => hz ((memX _).mpr h)
      have dt := RootDegrees.degree_total R ht z
      omega
    obtain ⟨c,hc,z,hz,cz⟩ := cross R ht t size X ⟨x,(memX _).mpr dx⟩ (fun i hi => (memX _).mp hi)
    have dc := winner c hc
    cases m with
    | false => exact ⟨z,c,c,((ht _ _).mp cz).1,(memX _).mp hz,del _ _ dc,fun _ => cz,by simp⟩
    | true =>
      by_cases back : ∃ u∈X, R u c
      · obtain ⟨u,hu,uc⟩ := back
        have du := (memX _).mp hu
        obtain ⟨a,ca,au⟩ := intersection (nb R c) (nb (rev R) u) u
          (fun h => ((ht _ _).mp uc).2 ((mem_nb _ _ _).mp h)) (fun h => ir u ((mem_nb (rev R) _ _).mp h)) (by omega)
        exact ⟨u,c,a,((ht _ _).mp uc).1.symm,du,del _ _ dc,by simp,fun _ =>
          ⟨(mem_nb _ _ _).mp ca,(mem_nb (rev R) _ _).mp au⟩⟩
      · have cp : R c p := (ht _ _).mpr ⟨fun eq => hc (eq ▸ (memX p).mpr dp),
            fun pc => back ⟨p,(memX _).mpr dp,pc⟩⟩
        exact ⟨x,c,p,fun eq => hc (eq ▸ (memX x).mpr dx),dx,del _ _ dc,by simp,fun _ => ⟨cp,px⟩⟩

end SumnerLocal.ThreeArmBounds.StarPacking
