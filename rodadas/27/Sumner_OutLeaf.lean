import Sumner_TwoLengths
import Sumner_ForkObstruction

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.OutLeaf
open Finset Graft

/-- Same eleven labels and same marked tip as in round 23. Label 6 now receives from 4. -/
noncomputable def edges : List (Labels × Labels) :=
  [(onSpine 0,onSpine 2),(onSpine 1,onSpine 2),(onSpine 2,onSpine 3),
   (onSpine 3,onSpine 4),(onSpine 4,onSpine 5),(onSpine 4,onSpine 6),
   (onSpine 0,onStar 0),(onStar 1,onStar 0),(onStar 2,onStar 0),(onStar 0,onStar 3)]
noncomputable def arm : Shape := ⟨Labels,inferInstance,onSpine 5,fun i j => (i,j) ∈ edges⟩

/-- Check all ordered pairs, including nonedges, against the original explicit tree. -/
theorem one_flip : ∀ i j : Labels, arm.arc i j ↔
    (SecondSite.arm.arc i j ∧ (i,j) ≠ (onSpine 6,onSpine 4)) ∨ (i,j) = (onSpine 4,onSpine 6) := by
  intro i j
  simp only [arm,SecondSite.arm,edges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · intro h
    rcases h with h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> simp [onSpine,onStar]
  · rintro (⟨h,ne⟩|⟨rfl,rfl⟩)
    · rcases h with h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> simp [onSpine,onStar] at *
    · simp


def Frame {V : Type} (R : V → V → Prop) (e : Fin 7 → V) : Prop :=
  R (e 0) (e 2) ∧ R (e 1) (e 2) ∧ R (e 2) (e 3) ∧
  R (e 3) (e 4) ∧ R (e 4) (e 5) ∧ R (e 4) (e 6)

theorem pack {V : Type} [Fintype V] {R : V → V → Prop} (f : Labels ↪ V)
    (sk : Frame R (fun i => f (onSpine i)))
    (pc : R (f (onSpine 0)) (f (onStar 0))) (ac : R (f (onStar 1)) (f (onStar 0)))
    (bc : R (f (onStar 2)) (f (onStar 0))) (cz : R (f (onStar 0)) (f (onStar 3))) :
    Copy arm V R (f (onSpine 5)) := by
  obtain ⟨pg,yg,gu,ub,bt,bx⟩ := sk
  refine ⟨f,rfl,?_⟩
  intro i j edge
  simp only [arm,edges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at edge
  rcases edge with h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> assumption

private noncomputable def spine : Fin 4 ↪ Labels :=
  ⟨[onSpine 2,onSpine 3,onSpine 4,onSpine 5].get,by decide⟩
private noncomputable def core : Fin 6 ↪ Labels :=
  ⟨[onSpine 0,onStar 0,onSpine 1,onStar 1,onStar 2,onStar 3].get,by decide⟩

/-- Forget the extra out-leaf. The remaining rooted stem is literally the round-19 tree. -/
theorem forget {V : Type} [Fintype V] {R : V → V → Prop} {t : V} (h : Copy arm V R t) :
    Copy (stem (forkShape false) false 3) V R t := by
  obtain ⟨f,root,arc⟩ := h
  apply Run.witness_iff.mp
  refine ⟨spine.trans f,core.trans f,?_,root,?_,?_⟩
  · intro i j eq
    exact (show ∀ i j, spine i ≠ core j by decide) i j (f.injective eq)
  · intro i
    apply arc
    exact (show ∀ k : Fin 3, (spine k.castSucc,spine k.succ) ∈ edges by
      simp only [edges,List.mem_cons,List.not_mem_nil,or_false]; decide) i
  · refine ⟨arc _ _ ?_,arc _ _ ?_,arc _ _ ?_,arc _ _ ?_,arc _ _ ?_,arc _ _ ?_⟩ <;>
      change _ ∈ edges <;> simp [edges,core,spine] <;> decide

theorem necessary {m N : ℕ} (h : Guaranteed (Copy arm) m N) : 7 ≤ m := by
  apply Run.lower (r:=3) (N:=N)
  intro V _ R ht M hm hv
  obtain ⟨t,tm,copy⟩ := h V R ht M hm hv
  exact ⟨t,tm,forget copy⟩

/-- Directed triangle followed by a transitive tail: the marked tip can
never be in the triangle or among the first three vertices of the tail. -/
theorem outside_six (k : ℕ) (t : Fin 3 ⊕ Fin (k+3))
    (marked : t.elim (fun _ => True) (fun i => i.val < 3)) :
    ¬ Copy arm (Fin 3 ⊕ Fin (k+3)) (Interior.triangleTail (k+3)) t := by
  intro copy
  obtain ⟨l,s,_,tip,chain,pg,_,yg,_⟩ := Run.witness_iff.mpr (forget copy)
  have onTail : ∃ j : Fin (k+3), l 0 = .inr j := by
    cases atZero : l 0 with
    | inr j => exact ⟨j,rfl⟩
    | inl a =>
      rw [atZero] at pg yg
      have unique : ∀ a i j : Fin 3, a.val=(i.val+1)%3 → a.val=(j.val+1)%3 → i=j := by decide
      have neq : s 0 ≠ s 2 := fun eq => (by decide : (0 : Fin 6) ≠ 2) (s.injective eq)
      cases hp : s 0 with
      | inr j => rw [hp] at pg; exact False.elim pg
      | inl i =>
        cases hy : s 2 with
        | inr j => rw [hy] at yg; exact False.elim yg
        | inl j =>
          rw [hp] at pg; rw [hy] at yg
          exact False.elim (neq (hp.trans ((congrArg Sum.inl (unique a i j pg yg)).trans hy.symm)))
  have next {a : Fin (k+3)} {b : Fin 3 ⊕ Fin (k+3)}
      (h : Interior.triangleTail (k+3) (.inr a) b) : ∃ j, b = .inr j ∧ a.val < j.val := by
    cases b with
    | inl i => exact False.elim h
    | inr j => exact ⟨j,rfl,h⟩
  obtain ⟨a,ha⟩ := onTail
  have h01 := chain 0; change Interior.triangleTail (k+3) (l 0) (l 1) at h01
  obtain ⟨b,hb,ab⟩ := next (ha ▸ h01)
  have h12 := chain 1; change Interior.triangleTail (k+3) (l 1) (l 2) at h12
  obtain ⟨c,hc,bc⟩ := next (hb ▸ h12)
  have h23 := chain 2; change Interior.triangleTail (k+3) (l 2) (l (Fin.last 3)) at h23
  obtain ⟨d,hd,cd⟩ := next (hc ▸ h23)
  rw [← tip,hd] at marked
  change d.val < 3 at marked; omega

/-- A concrete tournament on sixteen vertices and an explicit marked set of size six. -/
theorem counterexample16 :
    ∃ (R : (Fin 3 ⊕ Fin 13) → (Fin 3 ⊕ Fin 13) → Prop) (M : Finset (Fin 3 ⊕ Fin 13)),
      Fintype.card (Fin 3 ⊕ Fin 13) = 16 ∧ Tournament R ∧ M.card = 6 ∧
      ∀ t ∈ M, ¬ Copy arm (Fin 3 ⊕ Fin 13) R t := by
  let inc : (Fin 3 ⊕ Fin 3) ↪ (Fin 3 ⊕ Fin 13) := ⟨Sum.map id (fun i => ⟨i.val,by omega⟩),by decide⟩
  refine ⟨Interior.triangleTail 13,univ.map inc,by simp,Interior.triangleTail_law 13,by simp,?_⟩
  intro t ht
  obtain ⟨v,_,rfl⟩ := mem_map.mp ht
  apply outside_six 10
  cases v with
  | inl i => trivial
  | inr i => exact i.isLt

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.OutLeaf
