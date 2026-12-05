import Sumner_DoubleGate
import Sumner_CycleBudget

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17
open Finset MixedBrooms.Attachment.Graft
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

def Sees (l : Fin 8) (w : Fin 32) : Prop :=
  if sign l then Host (start (parent l)) w else Host w (start (parent l))
instance (l v) : Decidable (Sees l v) := by unfold Sees; infer_instance
noncomputable abbrev old := board Host parent sign start
theorem old_mem (l : Fin 8) (v : Fin 32) : v∈old l ↔ (∀ i, start i≠v) ∧ Sees l v := by
  rw [old,board,mem_candidates,mem_free]; rfl

private def seven : Fin 7 ↪ Fin 8 :=
  ⟨fun i => ([0,2,3,4,5,6,7] : List (Fin 8)).get! i.val,by decide⟩
private def sites : Fin 7 ↪ Fin 32 :=
  ⟨fun i => ([9,13,14,15,10,11,16] : List (Fin 32)).get! i.val,by decide⟩

theorem initial_rank : rank old=7 := by
  have low : Matches old 7 := ⟨seven,sites,fun i => (old_mem _ _).mpr
    ((by decide : ∀ j, (∀ k,start k≠sites j) ∧ Sees (seven j) (sites j)) i)⟩
  let rest : Finset (Fin 8) := {2,3,4,7}
  let room : Finset (Fin 32) := {9,10,11}
  have bound := cover_bound old rest room (by
    intro l outside v edge
    exact (by decide : ∀ i : Fin 8, i∉rest → ∀ w : Fin 32,
      ((∀ k,start k≠w) ∧ Sees i w) → w∈room) l outside v ((old_mem _ _).mp edge))
  exact le_antisymm (bound.trans_eq (by decide)) ((matches_iff _ _).mp low)

private noncomputable def neighbours (K : Finset (Fin 8)) : Finset (Fin 32) :=
  univ.filter (fun w => 9≤w.val ∧ ∃ l∈K, Sees l w)

theorem only_deficient_set (K : Finset (Fin 8)) :
    (K.biUnion old).card<K.card ↔ K={0,1,5,6} := by
  classical
  have eq : K.biUnion old=neighbours K := by
    ext w
    rw [mem_biUnion,neighbours,mem_filter]
    have rangeTest := (by decide : ∀ v : Fin 32, (∀ i,start i≠v) ↔ 9≤v.val) w
    constructor
    · rintro ⟨l,hl,h⟩
      obtain ⟨av,edge⟩ := (old_mem l w).mp h
      exact ⟨mem_univ _,rangeTest.mp av,l,hl,edge⟩
    · rintro ⟨_,hw,l,hl,edge⟩
      exact ⟨l,hl,(old_mem _ _).mpr ⟨rangeTest.mpr hw,edge⟩⟩
  rw [eq]
  exact (by decide : ∀ S : Finset (Fin 8), (neighbours S).card<S.card ↔ S={0,1,5,6}) K

/-- Five mobile labels, two distinct parents in the Hall obstruction and central degree two. -/
theorem mobile_profile :
    ((univ : Finset (Fin 9)) \ pinSet).card=5 ∧
    (({0,1,5,6} : Finset (Fin 8)).image parent)={0,8} ∧
    (univ.filter (fun j : Fin 9 => Tree (coreLabel j) (coreLabel 4) ∨
      Tree (coreLabel 4) (coreLabel j)))={3,5} := by decide

private def four : Fin 4 ↪ Fin 17 :=
  ⟨fun i => ([9,10,14,15] : List (Fin 17)).get! i.val,by decide⟩
private noncomputable def pool : Finset (Fin 32) := {4,9,10,11}

/-- The four critical leaves use precisely the four available candidates once pins
are excluded. Label 4 has to vacate the whole pool for a completion. -/
private theorem outside_pool (h : Fin 17 ↪ Fin 32) (ok : Full h) (p : Pinned (restrictCore h)) :
    h 4∉pool := by
  intro used
  have arcs : ∀ j : Fin 4, Tree 0 (four j) ∨ Tree 8 (four j) := by decide
  have loc : ∀ w : Fin 32, (∀ i∈pinSet, w≠start i) → (Host 0 w ∨ Host 8 w) → w∈pool := by decide
  have p₀ : h 0=0 := p 0 (by decide)
  have p₈ : h 8=8 := p 8 (by decide)
  have subset : (univ : Finset (Fin 4)).map (four.trans h) ⊆ pool.erase (h 4) := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    apply mem_erase.mpr
    refine ⟨fun e => (by decide : ∀ j, four j≠4) i (h.injective e), loc _ ?_ ?_⟩
    · intro a ha e
      have pin : h (coreLabel a)=start a := p a ha
      exact (by decide : ∀ j a, four j≠coreLabel a) i a (h.injective (e.trans pin.symm))
    · exact (arcs i).imp (fun e => p₀ ▸ ok _ _ e) (fun e => p₈ ▸ ok _ _ e)
  have bound := card_le_card subset
  rw [card_map] at bound
  have size : (univ : Finset (Fin 4)).card=4 := by decide
  have upper := (by decide : ∀ v∈pool, (pool.erase v).card<4) _ used
  omega

theorem forced_layout (h : Fin 17 ↪ Fin 32) (ok : Full h) (p : Pinned (restrictCore h)) :
    12≤(h 4).val ∧ ∀ i, restrictCore h i=layout true true (h 4) i := by
  have avoids := outside_pool h ok p
  rcases rigid_core (restrictCore h) p (fun i j a => ok _ _ a) with same|⟨hw,changed⟩
  · have c : h 4=4 := same 4
    exact False.elim (avoids (c ▸ (by decide : (4 : Fin 32)∈pool)))
  · exact ⟨(by decide : ∀ w : Fin 32, 9≤w.val → w∉pool → 12≤w.val) (h 4) hw avoids,changed⟩

/-- Exactly twenty target cores allow a full embedding, quantifying over all
assignments of leaves. -/
theorem completion_iff (g : Fin 9 ↪ Fin 32) :
    (∃ h : Fin 17 ↪ Fin 32, Full h ∧ Pinned (restrictCore h) ∧ restrictCore h=g) ↔
    ∃ z : Fin 32, 12≤z.val ∧ g=restrictCore (fullAt z) := by
  constructor
  · rintro ⟨h,ok,p,rfl⟩
    obtain ⟨hw,changed⟩ := forced_layout h ok p
    exact ⟨h 4,hw,Function.Embedding.ext (fun i => (changed i).trans ((all_destinations _ hw).2.2 i).symm)⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨fullAt z,(all_destinations _ hz).1,(all_destinations _ hz).2.1,rfl⟩

theorem twenty_exits : (univ.filter (fun w : Fin 32 => 12≤w.val)).card=20 := by decide

theorem one_site (z : Fin 32) (hz : 12≤z.val) :
    CycleCriterion.OneSite start (restrictCore (fullAt z)) 4 z := by
  have finite : ∀ w : Fin 32, 12≤w.val → ∀ v : Fin 32,
      (((∃ i,start i=v) ∧ ¬∃ i,restrictCore (fullAt w) i=v) ↔ v=4) ∧
      (((∃ i,restrictCore (fullAt w) i=v) ∧ ¬∃ i,start i=v) ↔ v=w) := by decide
  exact ⟨Set.ext (fun v => (finite z hz v).1),Set.ext (fun v => (finite z hz v).2)⟩

/-- Regardless of both endpoints, any legal one-site change with these parents
has two disjoint nontrivial cycles off the open chain, even without asking for leaves. -/
theorem two_cycles_unavoidable (g : Fin 9 ↪ Fin 32) (p : Pinned g) (ok : Legal g)
    {x z : Fin 32} (E : CycleCriterion.OneSite start g x z) :
    g 1≠start 1 ∧ g 5≠start 5 ∧ E.label 1≠E.root ∧ E.label 5≠E.root ∧
    E.label 1≠E.label 5 ∧
    (∀ j, E.label 1=E.label j ↔ j=1 ∨ j=3) ∧
    (∀ j, E.label 5=E.label j ↔ j=5 ∨ j=7) := by
  rcases rigid_core g p ok with original|⟨_,all⟩
  · have eq : g=start := Function.Embedding.ext original
    exact False.elim (E.endpoints.1.2 (eq.symm ▸ E.endpoints.1.1))
  · have a : g 1=start 3 := all 1
    have b : g 3=start 1 := all 3
    have c : g 5=start 7 := all 5
    have d : g 7=start 5 := all 7
    have apart : E.label 1≠E.label 5 := fun h =>
      (by decide : ¬((5 : Fin 9)=1 ∨ (5 : Fin 9)=3)) ((E.transposition_labels 1 3 5 a b).mp h)
    exact ⟨fun h => (by decide : (3 : Fin 32)≠1) (a.symm.trans h),
      fun h => (by decide : (7 : Fin 32)≠5) (c.symm.trans h),E.two_cycle_off_chain 1 3 a b,
      E.two_cycle_off_chain 5 7 c d,apart,fun j => E.transposition_labels 1 3 j a b,
      fun j => E.transposition_labels 5 7 j c d⟩

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17
