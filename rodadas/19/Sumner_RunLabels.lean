import Sumner_LeafSlots

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Run
open Graft Finset

/-- The six off-spine labels are p, c, y, a, b and z, respectively. -/
def Core {V : Type} (R : V → V → Prop) (g : V) (s : Fin 6 → V) : Prop :=
  R (s 0) g ∧ R (s 0) (s 1) ∧ R (s 2) g ∧ R (s 3) (s 1) ∧
  R (s 4) (s 1) ∧ R (s 1) (s 5)

def Witness {V : Type} (R : V → V → Prop) (r : ℕ) (u : V) : Prop :=
  ∃ (l : Fin (r+1) ↪ V) (s : Fin 6 ↪ V), (∀ i j, l i ≠ s j) ∧ l (Fin.last r) = u ∧
    (∀ i : Fin r, R (l i.castSucc) (l i.succ)) ∧ Core R (l 0) s

private noncomputable def prepend {V : Type} {n : ℕ} (v : V) (t : Fin n ↪ V)
    (fresh : ∀ i, v ≠ t i) : Fin (n+1) ↪ V :=
  ⟨Fin.cases v t,by
    intro i j
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp [fresh,fun i => (fresh i).symm]⟩

private theorem arrows {V : Type} {R : V → V → Prop} (f : Fin 7 → V) :
    (∀ i j : Fin 7, (forkShape false).arc i j → R (f i) (f j)) ↔ Core R (f 0) (fun j => f j.succ) := by
  constructor
  · intro h; exact ⟨h 1 0 (by simp [forkShape]),h 1 2 (by simp [forkShape]),
      h 3 0 (by simp [forkShape]),h 4 2 (by simp [forkShape]),h 5 2 (by simp [forkShape]),
      h 2 6 (by simp [forkShape])⟩
  · rintro ⟨pg,pc,yg,ac,bc,cz⟩ i j arc
    simp only [forkShape,Bool.false_eq_true,if_false,List.mem_cons,List.not_mem_nil,or_false,
      Prod.mk.injEq] at arc
    rcases arc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption

/-- The spine coordinates give precisely the same rooted labelled tree as
the previous rounds, including at length zero. -/
theorem witness_iff {V : Type} [Fintype V] {R : V → V → Prop} {r : ℕ} {u : V} :
    Witness R r u ↔ Copy (stem (forkShape false) false r) V R u := by
  constructor
  · rintro ⟨l,s,sep,root,chain,core⟩
    let f := prepend (l 0) s (sep 0)
    have edges := (arrows (R := R) f).mpr core
    cases r with
    | zero => exact ⟨f,root,edges⟩
    | succ k =>
      let line : Fin (k+1) ↪ V := ⟨fun i => l i.succ,fun _ _ h => Fin.succ_inj.mp (l.injective h)⟩
      let emb := combine line f (by
        intro i j; induction j using Fin.cases with
        | zero => exact fun h => Fin.succ_ne_zero i (l.injective h)
        | succ j => exact sep _ _)
      refine ⟨emb,root,?_⟩
      intro i j h
      rcases h with ⟨x,y,rfl,rfl,xy⟩ | ⟨a,h⟩ | h
      · exact edges x y xy
      · obtain ⟨rfl,rfl⟩ := h; exact chain a.succ
      · obtain ⟨rfl,rfl⟩ := h; exact chain 0
  · cases r with
    | zero =>
      rintro ⟨f,root,arc⟩
      let l : Fin 1 ↪ V := ⟨fun _ => f (0 : Fin 7),fun _ _ _ => Subsingleton.elim _ _⟩
      let s : Fin 6 ↪ V := ⟨fun j => f j.succ,fun _ _ h => Fin.succ_inj.mp (f.injective h)⟩
      exact ⟨l,s,fun _ j h => (Fin.succ_ne_zero j) (f.injective h).symm,root,(fun i => Fin.elim0 i),(arrows f).mp arc⟩
    | succ k =>
      rintro ⟨f,root,arc⟩
      let line : Fin (k+1) ↪ V := ⟨fun i => f (.inl i),fun _ _ h => Sum.inl.inj (f.injective h)⟩
      let l := prepend (f (.inr (0 : Fin 7))) line (fun _ h => Sum.noConfusion (f.injective h))
      let s : Fin 6 ↪ V := ⟨fun j => f (.inr j.succ),fun _ _ h => Fin.succ_inj.mp (Sum.inr.inj (f.injective h))⟩
      refine ⟨l,s,?_,root,?_,(arrows (fun j => f (.inr j))).mp (fun i j h => arc _ _ (Or.inl ⟨i,j,rfl,rfl,h⟩))⟩
      · intro i j; induction i using Fin.cases with
        | zero => exact fun h => Fin.succ_ne_zero j (Sum.inr.inj (f.injective h)).symm
        | succ i => exact fun h => Sum.noConfusion (f.injective h)
      · intro i; induction i using Fin.cases with
        | zero => exact arc _ _ (Or.inr (Or.inr ⟨rfl,rfl⟩))
        | succ i => exact arc _ _ (Or.inr (Or.inl ⟨i,rfl,rfl⟩))

/-- Lift a copy in a smaller host and add a fresh endpoint. -/
theorem push {V U : Type} {R : V → V → Prop} (inc : U ↪ V) {r : ℕ} {t : U} {u : V}
    (fresh : ∀ x, inc x ≠ u) (edge : R (inc t) u)
    (old : Witness (fun x y => R (inc x) (inc y)) r t) : Witness R (r+1) u := by
  obtain ⟨l,s,sep,root,chain,core⟩ := old
  let next : Fin (r+2) → V := Fin.lastCases u (fun j => inc (l j))
  have inj : Function.Injective next := by
    intro i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [next,fresh,fun x => (fresh x).symm]
  refine ⟨⟨next,inj⟩,s.trans inc,?_,by simp [next],?_,?_⟩
  · intro i j; change next i ≠ inc (s j)
    induction i using Fin.lastCases <;> simp [next,fun x => (fresh x).symm,sep]
  · intro i; induction i using Fin.lastCases with
    | last => simpa [next,root] using edge
    | cast i =>
      change R (next i.castSucc.castSucc) (next i.succ.castSucc)
      simpa [next] using chain i
  · exact core

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Run
