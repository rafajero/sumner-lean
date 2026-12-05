import Sumner_BranchJoin

namespace SumnerLocal.ThreeArmBounds.Pivot.BilateralFork
open Finset MixedBrooms SinkExtension Attachment.Graft BranchJoin ForkSavings
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

private theorem three (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have h : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
  exact h i

/-- A cyclic triple for the inward tips, and a transitive triple for the outward tips.
In both cases one tip is a successor of the pivot. -/
theorem marked_triangle {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (L : Finset V) (s : Bool) {k : ℕ} (pos : 2 ≤ k) (size : 0<L.card)
    (reg : ∀ v ∈ L, StarPacking.deg R L v=k) :
    ∃ c ∈ L, ∃ p ∈ L, ∃ u ∈ L, R c p ∧ R p u ∧ orient R s c u := by
  classical
  obtain ⟨c,hc⟩ := card_pos.mp size
  let C := L.filter (R c)
  have cc : C.card=k := reg c hc
  cases s
  · obtain ⟨p,hpc⟩ := card_pos.mp (show 0<C.card by omega)
    obtain ⟨hp,cp⟩ := mem_filter.mp hpc
    let P := L.filter (R p)
    have pc : P.card=k := reg p hp
    by_contra! missing
    have sub : P ⊆ C.erase p := by
      intro u hu
      obtain ⟨hl,pu⟩ := mem_filter.mp hu
      have bad : ¬R u c := fun uc => missing c hc p hp u hl cp pu uc
      have cu : R c u := (ht _ _).mpr ⟨fun eq => ((ht _ _).mp cp).2 (eq ▸ pu),bad⟩
      exact mem_erase.mpr ⟨((ht _ _).mp pu).1.symm,mem_filter.mpr ⟨hl,cu⟩⟩
    have h := card_le_card sub
    rw [card_erase_of_mem hpc] at h
    omega
  · obtain ⟨p,hp,u,hu,ne⟩ := one_lt_card.mp (show 1<C.card by omega)
    obtain ⟨pl,cp⟩ := mem_filter.mp hp
    obtain ⟨ul,cu⟩ := mem_filter.mp hu
    by_cases pu : R p u
    · exact ⟨c,hc,p,pl,u,ul,cp,pu,cu⟩
    · exact ⟨c,hc,u,ul,p,pl,cu,(ht _ _).mpr ⟨ne.symm,pu⟩,cp⟩

/-- In the saturated small block one of the tips can be placed outside the
predecessors of the pivot, leaving r distinct predecessors for ordinary leaves. -/
theorem regular_fork {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (L : Finset V) (r : ℕ) (hr : 0<r) (s : Bool) (size : L.card=2*(r+2)+1)
    (regIn : ∀ p ∈ L, StarPacking.deg (rev R) L p=r+2) :
    ∃ p ∈ L, ∃ g : (Fin 3 ⊕ Fin r) ↪ V,
      (∀ i, g i ∈ L) ∧ (∀ i, g i ≠ p) ∧
      (∀ i j, Padded (Tips s) r i j → R (g i) (g j)) ∧
      ∀ i, roots 0 i → R (g i) p := by
  classical
  have regOut (v) (hv : v ∈ L) : StarPacking.deg R L v=r+2 := by
    have h := StarPacking.degree_flip R ht L hv
    have rr := regIn v hv
    change StarPacking.deg R L v+StarPacking.deg (rev R) L v+1=L.card at h
    omega
  obtain ⟨c,hc,p,hp,u,hu,cp,pu,cu⟩ := marked_triangle R ht L s (by omega) (by omega) regOut
  let S := L.filter (orient R s c)
  have ss : S.card=r+2 := by cases s <;> first | exact regIn c hc | exact regOut c hc
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<((S.erase p).erase u).card by
    have := pred_card_le_card_erase (s:=S) (a:=p)
    have := pred_card_le_card_erase (s:=S.erase p) (a:=u)
    omega)
  obtain ⟨vu,hv⟩ := mem_erase.mp hv
  obtain ⟨vp,hv⟩ := mem_erase.mp hv
  obtain ⟨vl,cv⟩ := mem_filter.mp hv
  let g : Fin 3 ↪ V := ⟨[c,u,v].get,List.nodup_iff_injective_get.mp (by
    simp [List.nodup_cons,((orient_law ht s _ _).mp cu).1,((orient_law ht s _ _).mp cv).1,vu.symm])⟩
  let I := L.filter (fun z => R z p)
  have ic : I.card=r+2 := regIn p hp
  let K := (I.erase c).erase v
  obtain ⟨T,sub,ct⟩ := le_card_iff_exists_subset_card.mp (show r≤K.card by
    have := pred_card_le_card_erase (s:=I) (a:=c)
    have := pred_card_le_card_erase (s:=I.erase c) (a:=v)
    dsimp [K]; omega)
  let o := labels T ct
  have info j := mem_erase.mp (sub (labels_mem T ct j))
  have mid j := mem_erase.mp (info j).2
  have old j := mem_filter.mp (mid j).2
  let f := combine g o (by
    intro i j eq
    rcases three i with rfl|rfl|rfl
    · exact (mid j).1 eq.symm
    · change u=o j at eq
      exact ((ht _ _).mp pu).2 (eq.symm ▸ (old j).2)
    · exact (info j).1 eq.symm)
  refine ⟨p,hp,f,?_,?_,?_,?_⟩
  · rintro (i|j)
    · rcases three i with rfl|rfl|rfl; exacts [hc,hu,vl]
    · exact (old j).1
  · rintro (i|j)
    · rcases three i with rfl|rfl|rfl; exacts [((ht _ _).mp cp).1,((ht _ _).mp pu).1.symm,vp]
    · exact ((ht _ _).mp (old j).2).1
  · rintro (i|i) (j|j) e
    all_goals try exact e.elim
    change Tips s i j at e
    rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl <;>
      cases s <;> first | exact cu | exact cv | exact False.elim (by revert e; decide)
  · rintro (i|j) h
    · change i=0 at h; subst i; exact cp
    · exact (old j).2

end SumnerLocal.ThreeArmBounds.Pivot.BilateralFork
