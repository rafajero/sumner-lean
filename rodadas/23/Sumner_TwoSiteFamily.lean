import Sumner_SecondBranch
import Sumner_BendFirst

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite
open Finset Graft

/-- An initial segment of six in a transitive tournament cannot receive the arm's root:
seven distinct labels are the root or have a directed path into it. -/
theorem min_marks {m N : ℕ} (good : Guaranteed (Copy arm) m N) : 7 ≤ m := by
  classical
  by_contra hm
  let V := Fin (N+7)
  let R (a b : V) := a.val < b.val
  have law : Tournament R := by
    intro a b; change a.val < b.val ↔ a ≠ b ∧ ¬ b.val < a.val
    rw [← Fin.val_ne_iff]; omega
  let firstSix : Fin 6 ↪ V := ⟨fun i => ⟨i.val,by omega⟩,fun _ _ eq => Fin.ext (congrArg (fun z : V => z.val) eq)⟩
  obtain ⟨tip,htip,f,root,edges⟩ := good V R law (univ.map firstSix) (by simp; omega) (by simp [V])
  obtain ⟨j,_,rfl⟩ := mem_map.mp htip
  let l (i : Fin 7) := f (onSpine i)
  have get (i j : Fin 7) (h : arm.arc (onSpine i) (onSpine j)) : (l i).val < (l j).val :=
    edges _ _ h
  have h₀ := get 0 2 (by simp [arm])
  have h₁ := get 1 2 (by simp [arm])
  have h₂ := get 2 3 (by simp [arm])
  have h₃ := get 3 4 (by simp [arm])
  have h₄ := get 4 5 (by simp [arm])
  have h₆ := get 6 4 (by simp [arm])
  have last : (l 5).val < 6 := by
    change (f arm.root).val < 6; rw [root]; exact j.isLt
  have small (i : Fin 7) : (l i).val < 6 := by
    have cases7 : ∀ k : Fin 7, k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by decide
    rcases cases7 i with h|h|h|h|h|h|h <;> rw [h] <;> omega
  let smallMap : Fin 7 ↪ Fin 6 := ⟨fun i => ⟨(l i).val,small i⟩,by
    intro i j eq
    have h : l i = l j := Fin.ext (congrArg (fun z : Fin 6 => z.val) eq)
    exact Sum.inl.inj (f.injective h)⟩
  have absurd := Fintype.card_le_of_injective _ smallMap.injective
  simp at absurd

theorem exact_marks (m N : ℕ) (space : 16 ≤ N) :
    Guaranteed (Copy arm) m N ↔ 7 ≤ m := by
  refine ⟨min_marks,?_⟩
  intro hm V _ R ht M marks room
  exact marked_arm V R ht M (hm.trans marks) (space.trans room)

noncomputable abbrev twoSite (t u : ℕ) := shape true arm t u

theorem order (t u : ℕ) : Fintype.card (HubNodes (twoSite t u) 4 0) = t+u+18 := by
  simp [twoSite,shape,extend,HubNodes,arm,Labels]; omega

/-- One outgoing leaf at v. The two constraints are the residual host cutoff
and the degree cutoff. They coincide at t=2. -/
theorem one_out {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (t : ℕ) (space : t+24 ≤ Fintype.card V) (degrees : 2*t+22 ≤ Fintype.card V) :
    HubCopy R true (twoSite t 1) 4 0 := by
  let K := max (t+19) (2*t+17)
  have cert := marked marked_arm true t 1 (fewer (7+t+1) (by omega)) (K := K)
    (by dsimp [K]; omega) (by dsimp [K]; omega)
  apply hub R ht true cert 4 0 <;> dsimp [K] <;> omega

theorem twenty_in_twentyfive {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (room : 25 ≤ Fintype.card V) : HubCopy R true (twoSite 1 1) 4 0 :=
  one_out R ht 1 room (by omega)

/-- Arbitrary counts of leaves at v, with the additional incoming leaf at u₂ fixed. -/
theorem all_leaves {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (t u : ℕ) (room : 2*t+25+(2*u-1)+1 ≤ Fintype.card V) :
    HubCopy R true (twoSite t u) 4 0 := by
  apply bend_first marked_arm R ht <;> omega

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite
