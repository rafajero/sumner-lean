import Sumner_PairCensus
import Sumner_ChainWitness

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.PairCensus
open Finset Forced17 MixedBrooms.Attachment.Graft
open DirectionExamples (D)
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

/-- Relate the certificate directly to full embeddings of the original 17 labels. -/
theorem full_gives_eight (rel : Fin 32 → Fin 32 → Prop) (h : Fin 17 ↪ Fin 32) (pres : ∀ i j, Forced17.Tree i j → rel (h i) (h j)) :
    8≤rank (board rel parent sign (restrictCore h)) := by
  let leaf (l : Fin 8) : Fin 17 := ⟨9+l.val,by omega⟩
  have label : ∀ l : Fin 8, if sign l then Forced17.Tree (coreLabel (parent l)) (leaf l)
        else Forced17.Tree (leaf l) (coreLabel (parent l)) := by decide
  let right : Fin 8 ↪ Fin 32 := ⟨fun l => h (leaf l),fun _ _ e =>
    Fin.ext (by have eq := congrArg Fin.val (h.injective e); dsimp [leaf] at eq; omega)⟩
  apply (matches_iff _ _).mp
  refine ⟨Function.Embedding.refl _,right,fun l => (mem_candidates _ _ _ _ _).mpr ⟨?_,?_⟩⟩
  · apply (mem_free _ _).mpr
    intro i e
    have bad := congrArg Fin.val (h.injective (show h (coreLabel i)=h (leaf l) from e))
    dsimp [leaf,coreLabel] at bad
    omega
  · have arc := label l
    cases s : sign l <;> simp [s] at arc <;> simp [orient,s,right,restrictCore,pres _ _ arc]

private def oldLeft (j : Fin 7) := ([0,2,3,4,5,6,7] : List (Fin 8)).get! j.val
private def oldRight (j : Fin 7) := ([10,12,15,14,11,9,13] : List (Fin 32)).get! j.val

theorem initial_rank : rank (board ThreeMove.R parent sign start)=7 := by
  have body : TerminalPair.Legal D ThreeMove.R start := by unfold TerminalPair.Legal; decide
  have upper := pair_obstruction true start body (i:=0) (j:=1) (by decide) (Or.inl rfl) (fun _ _ _ => rfl)
  change rank (board ThreeMove.R parent sign start)≤7 at upper
  have data : (∀ i j, oldLeft i=oldLeft j → i=j) ∧ (∀ i j, oldRight i=oldRight j → i=j) ∧
      ∀ j, (∀ i, start i≠oldRight j) ∧
        (if sign (oldLeft j) then ThreeMove.R (start (parent (oldLeft j))) (oldRight j)
          else ThreeMove.R (oldRight j) (start (parent (oldLeft j)))) := by decide
  have lower := (matches_iff (board ThreeMove.R parent sign start) 7).mp
    ⟨⟨oldLeft,data.1⟩,⟨oldRight,data.2.1⟩,fun j => (mem_candidates _ _ _ _ _).mpr
      ⟨(mem_free _ _).mpr (data.2.2 j).1,(data.2.2 j).2⟩⟩
  omega


private theorem covering_pair : ∀ S : Finset (Fin 9), S.card≤2 →
    ∃ i j : Fin 9, i<j ∧ ∀ k∈S, k=i ∨ k=j := by decide

theorem three_necessary (h : Fin 17 ↪ Fin 32)
    (pres : ∀ i j, Forced17.Tree i j → ThreeMove.R (h i) (h j)) : 3≤(SevenSite.movedCore h).card := by
  classical
  have high := full_gives_eight ThreeMove.R h pres
  let g := restrictCore h
  have leg : TerminalPair.Legal D (host true) g := fun i j arc => pres _ _ arc
  by_contra! small
  obtain ⟨i,j,order,subset⟩ := covering_pair (SevenSite.movedCore h) (by omega)
  have low := pair_obstruction true g leg order (Or.inl rfl) (fun k ki kj => by
    by_contra moved
    have mem : k∈SevenSite.movedCore h := mem_filter.mpr ⟨mem_univ _,moved⟩
    exact (subset k mem).elim ki kj)
  exact (by decide : ¬8≤7) (high.trans low)

theorem three_attained : ∃ h : Fin 17 ↪ Fin 32,
    (∀ i j, Forced17.Tree i j → ThreeMove.R (h i) (h j)) ∧
    SevenSite.movedCore h=({2,3,4}:Finset (Fin 9)) ∧ (SevenSite.movedCore h).card=3 := by
  classical
  let h : Fin 17 ↪ Fin 32 := ⟨ThreeMove.copy,ThreeMove.full_copy.1⟩
  have eq : SevenSite.movedCore h=({2,3,4}:Finset (Fin 9)) := by
    ext i
    simp only [SevenSite.movedCore,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    change (¬ThreeMove.copy (coreLabel i)=start i) ↔ _
    rw [ThreeMove.full_copy.2.2 i]
    tauto
  exact ⟨h,ThreeMove.full_copy.2.1,eq,eq ▸ (by decide : ({2,3,4} : Finset (Fin 9)).card=3)⟩

/-- When only one formerly occupied site is released, a full copy is possible
by moving five core images; this witness moves an end parent. -/
def oneVacancy (i : Fin 17) : Fin 32 :=
  ([12,3,2,0,5,1,6,7,8,15,9,29,14,13,11,10,4] : List (Fin 32)).get! i.val

theorem one_vacancy_witness : Function.Injective oneVacancy ∧
    (∀ i j, Forced17.Tree i j → ThreeMove.R (oneVacancy i) (oneVacancy j)) ∧
    (∀ i : Fin 9, oneVacancy (coreLabel i)=start i ↔ i≠0 ∧ i≠1 ∧ i≠3 ∧ i≠4 ∧ i≠5) ∧
    (∀ v : Fin 32, (∃ i : Fin 9, oneVacancy (coreLabel i)=v) ↔ (v.val<9 ∧ v≠4) ∨ v=12) := by
  change (∀ i j, oneVacancy i=oneVacancy j → i=j) ∧ _
  decide

private def oldCopy (m : Fin 3) (i : Fin 17) : Fin 32 :=
  ((if m=0 then [0,2,12,3,4,5,6,7,8,10,9,13,29,15,11,1,14]
    else if m=1 then [0,1,12,21,4,5,6,7,8,10,9,13,29,2,11,3,14]
    else [0,1,2,3,4,21,12,7,8,10,9,6,14,29,11,5,13]) : List (Fin 32)).get! i.val

private theorem old_cases : ∀ i j : Fin 9, candidatePair i j →
    ∃ m : Fin 3, (∀ a b, oldCopy m a=oldCopy m b → a=b) ∧
    (∀ a b, Forced17.Tree a b → SevenSite.R (oldCopy m a) (oldCopy m b)) ∧
    ∀ k, oldCopy m (coreLabel k)=start k ↔ k≠i ∧ k≠j := by decide

/-- Classification of all 36 possible supports of an optimal two-label change in R81. -/
theorem old_pair_iff {i j : Fin 9} (order : i<j) :
    (∃ h : Fin 17 ↪ Fin 32, (∀ a b, Forced17.Tree a b → SevenSite.R (h a) (h b)) ∧
      SevenSite.movedCore h=({i,j}:Finset (Fin 9))) ↔ candidatePair i j := by
  classical
  constructor
  · rintro ⟨h,pres,moved⟩
    by_contra other
    let g := restrictCore h
    have leg : TerminalPair.Legal D (host false) g := fun a b arc => pres _ _ arc
    have upper := pair_obstruction false g leg order (Or.inr other) (fun k ki kj => by
      by_contra ne
      have member : k∈SevenSite.movedCore h := mem_filter.mpr ⟨mem_univ _,ne⟩
      simp [moved,ki,kj] at member)
    exact (by decide : ¬8≤7) ((full_gives_eight SevenSite.R h pres).trans upper)
  · intro good
    obtain ⟨m,inj,pres,where_⟩ := old_cases i j good
    let h : Fin 17 ↪ Fin 32 := ⟨oldCopy m,inj⟩
    refine ⟨h,pres,?_⟩
    ext k
    simp only [SevenSite.movedCore,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    change (¬oldCopy m (coreLabel k)=start k) ↔ _
    rw [where_ k]
    tauto

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.PairCensus
