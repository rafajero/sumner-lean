import Sumner_RunBound

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Run
open Graft Finset

/-- The first three vertices form a directed triangle. Every later vertex
is above them in the linear order and receives all arrows from earlier vertices. -/
private def block {n : ℕ} (i j : Fin n) : Prop :=
  if i.val < 3 ∧ j.val < 3 then (i.val+1)%3 = j.val else i.val < j.val

private theorem block_law (n : ℕ) : Tournament (@block n) := by
  have tri : ∀ i j : Fin 3, (i.val+1)%3 = j.val ↔ i.val ≠ j.val ∧ (j.val+1)%3 ≠ i.val := by decide
  intro i j
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;>
    simp only [block,hi,hj,and_self,if_true,if_false,false_and,and_false,← Fin.val_ne_iff] <;>
    first | exact tri ⟨_,by assumption⟩ ⟨_,by assumption⟩ | omega

private theorem starts_late {n : ℕ} {g p y : Fin n}
    (pg : block p g) (yg : block y g) (py : p ≠ y) : 3 ≤ g.val := by
  by_contra small
  have hg : g.val < 3 := by omega
  have pred {x : Fin n} (xg : block x g) : x.val < 3 ∧ (x.val+1)%3 = g.val := by
    by_cases hx : x.val < 3
    · exact ⟨hx,by simpa [block,hx,hg] using xg⟩
    · simp [block,hx] at xg; omega
  obtain ⟨hp,ep⟩ := pred pg
  obtain ⟨hy,ey⟩ := pred yg
  have unique : ∀ i j : Fin 3, (i.val+1)%3 = (j.val+1)%3 → i.val = j.val := by decide
  exact py (Fin.ext (unique ⟨_,hp⟩ ⟨_,hy⟩ (ep.trans ey.symm)))

private theorem outside {n r : ℕ} {u : Fin n} (copy : Witness (@block n) r u) : r+3 ≤ u.val := by
  obtain ⟨l,s,_,root,chain,pg,_,yg,_⟩ := copy
  have start := starts_late pg yg (fun eq => (by decide : (0 : Fin 6) ≠ 2) (s.injective eq))
  have climb (j : ℕ) (hj : j < r+1) : j+3 ≤ (l ⟨j,hj⟩).val := by
    induction j with
    | zero => exact start
    | succ j ih =>
      have prev := ih (by omega)
      let i : Fin r := ⟨j,by omega⟩
      have ge : 3 ≤ (l i.castSucc).val := by exact le_trans (by omega) prev
      have h := chain i
      have step : (l i.castSucc).val < (l i.succ).val := by simpa [block,Nat.not_lt_of_ge ge] using h
      change j+3 ≤ (l i.castSucc).val at prev
      change j+1+3 ≤ (l i.succ).val; omega
  rw [← root]; exact climb r (by omega)

/-- A block of r+3 prescribed roots can fail at any size ≥r+3, hence
even allowing an arbitrary host cutoff cannot lower the required count. -/
theorem lower {r m N : ℕ} (good : Guaranteed (Copy (stem (forkShape false) false r)) m N) :
    r+4 ≤ m := by
  classical
  by_contra hm
  let inc : Fin (r+3) ↪ Fin (r+3+N) := ⟨fun i => ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (fun z : Fin (r+3+N) => z.val) h)⟩
  obtain ⟨u,marked,cp⟩ := good _ _ (block_law (r+3+N)) (univ.map inc)
    (by simp; omega) (by simp)
  obtain ⟨i,_,rfl⟩ := mem_map.mp marked
  have late := outside (witness_iff.mpr cp)
  exact (Nat.not_le_of_lt i.isLt) late

theorem exact_marks (r m N : ℕ) (size : 2*r+11 ≤ N) :
    Guaranteed (Copy (stem (forkShape false) false r)) m N ↔ r+4 ≤ m := by
  refine ⟨lower,?_⟩
  intro enough U _ R ht M hm room
  exact upper r U R ht M (enough.trans hm) (size.trans room)

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Run
