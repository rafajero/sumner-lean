import Sumner_PathFan
import Mathlib.Data.Fintype.Sum

namespace SumnerLocal.MixedBrooms.Attachment.PathFan
open Finset

-- Clockwise distance in the regular block, using the convention of round 14.
private noncomputable def dist {n : ℕ} (u v : Fin n) : ℕ :=
  if u.val < v.val then v.val-u.val else v.val+n-u.val

private theorem positive {n : ℕ} (u v : Fin n) : 0 < dist u v := by
  have := u.isLt; simp only [dist]; split <;> omega

private theorem cancel {n : ℕ} (u : Fin n) : Function.Injective (dist u) := by
  intro v w eq; apply Fin.ext
  have hv := v.isLt; have hw := w.isLt
  simp only [dist] at eq; split at eq <;> split at eq <;> omega

abbrev Blocks (k s : ℕ) := Fin k ⊕ Fin (2*s+1)
private noncomputable def blocks (k s : ℕ) (x y : Blocks k s) : Prop :=
  Sum.elim (fun u => Sum.elim (fun v => u < v) (fun _ => True) y)
    (fun u => Sum.elim (fun _ => False) (fun v => dist u v ≤ s) y) x

private theorem blocks_law (k s : ℕ) : Tournament (blocks k s) := by
  intro x y
  cases x with
  | inl u => cases y with
    | inl v => change u.val < v.val ↔ Sum.inl u ≠ (Sum.inl v : Blocks k s) ∧ ¬ v.val < u.val
               simp only [Ne,Sum.inl.injEq,Fin.ext_iff]; omega
    | inr v => simp [blocks]
  | inr u => cases y with
    | inl v => simp [blocks]
    | inr v =>
      simp only [blocks,Sum.elim_inr,Ne,Sum.inr.injEq,Fin.ext_iff,dist]
      have hu := u.isLt; have hv := v.isLt; split <;> split <;> omega

private theorem top_chain {k s : ℕ} (L : List (Blocks k s)) (u : Fin k)
    (chain : List.Chain (fun x y => blocks k s y x) (.inl u) L) :
    ∀ x ∈ (Sum.inl u)::L, ∃ z : Fin k, x = .inl z := by
  induction L generalizing u with
  | nil => intro x hx; exact ⟨u,by simpa using hx⟩
  | cons y L ih =>
    obtain ⟨yu,tail⟩ := List.chain_cons.mp chain
    cases y with
    | inr y => exact False.elim yu
    | inl y =>
      intro x hx; rcases List.mem_cons.mp hx with e | old
      · exact ⟨u,e⟩
      · exact ih y tail _ old

/-- k vertices above a regular block of order 2s+1 obstruct a (k+1)-vertex
path followed by s+1 outgoing choices. -/
theorem fan_obstruction (k s : ℕ) :
    ∃ (R : Blocks k s → Blocks k s → Prop), Tournament R ∧ ¬ Fan R univ k (s+1) := by
  classical
  refine ⟨blocks k s,blocks_law k s,?_⟩
  rintro ⟨v,L,P,len,nd,chain,_,cp,marks⟩
  cases v with
  | inl v =>
    let upper : Fin k ↪ Blocks k s := ⟨Sum.inl,Sum.inl_injective⟩
    have sub : (Sum.inl v::L).toFinset ⊆ univ.map upper := by
      intro x hx
      obtain ⟨z,rfl⟩ := top_chain L v chain x (List.mem_toFinset.mp hx)
      exact mem_map.mpr ⟨z,mem_univ _,rfl⟩
    have h := card_le_card sub
    rw [List.toFinset_card_of_nodup nd,List.length_cons,len,card_map,card_univ,Fintype.card_fin] at h
    omega
  | inr v =>
    have lift (z : {x // x ∈ P}) : ∃ i : Fin (2*s+1), z.val = .inr i ∧ dist v i ≤ s := by
      have edge := (marks z z.property).2.2
      cases eq : z.val with
      | inl i => rw [eq] at edge; exact False.elim edge
      | inr i => rw [eq] at edge; exact ⟨i,rfl,edge⟩
    choose idx repr bound using lift
    let slot (z : {x // x ∈ P}) : Fin s :=
      ⟨dist v (idx z)-1,by have := bound z; have := positive v (idx z); omega⟩
    have inj : Function.Injective slot := by
      intro x y eq; have h := congrArg Fin.val eq
      change dist v (idx x)-1 = dist v (idx y)-1 at h
      have hx := positive v (idx x); have hy := positive v (idx y)
      have same : idx x = idx y := cancel v (by omega)
      exact Subtype.ext ((repr x).trans ((congrArg Sum.inr same).trans (repr y).symm))
    have h := Fintype.card_le_of_injective slot inj
    rw [Fintype.card_coe,Fintype.card_fin,cp] at h; omega

def ForcesFan (k m N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (R : V → V → Prop), Tournament R →
    N ≤ Fintype.card V → Fan R univ k m

theorem exact_fan_order (k m N : ℕ) (pos : 0 < m) : ForcesFan k m N ↔ k+2*m ≤ N := by
  constructor
  · intro guaranteed; by_contra! small
    cases m with
    | zero => omega
    | succ s =>
      obtain ⟨R,law,bad⟩ := fan_obstruction k s
      exact bad (guaranteed _ R law (by simp [Blocks]; omega))
  · intro bound V _ R ht room
    exact path_fan R ht univ k m pos (by rw [card_univ]; omega)

end SumnerLocal.MixedBrooms.Attachment.PathFan
