import Sumner_LongWindow
import Sumner_Stretch
import Sumner_CoupledEnds

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long
variable {V : Type}

private theorem links_mono {E D : Fin 10 → Fin 10 → Prop} {w : Fin 10 → Fin 10}
    (h : ∀ i j, E i j → D i j) (al : Links E w) : Links D w := by
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := al
  exact ⟨h _ _ a,h _ _ b,h _ _ c,h _ _ d,h _ _ e,h _ _ f,h _ _ g,h _ _ i,h _ _ j⟩

theorem along {m : ℕ} (R : V → V → Prop) (e : Fin (m+10) → V)
    (path : ∀ i : Fin (m+9), R (e i.castSucc) (e i.succ)) (i j : Fin (m+10))
    (eq : j.val = i.val+1) : R (e i) (e j) := by
  let a : Fin (m+9) := ⟨i.val,by omega⟩
  have s : a.succ = j := Fin.ext eq.symm
  exact s ▸ path a

/-- Expand the central slot, retaining the designated last vertex and all the edges of the tree. -/
theorem lift_walk {m : ℕ} (R : V → V → Prop) (e : Fin (m+10) → V)
    (path : ∀ i : Fin (m+9), R (e i.castSucc) (e i.succ))
    (w : Fin 10 ↪ Fin 10) (c : Fin 10) (hc : 2 ≤ c.val ∧ c.val < 7)
    (hit : w c = 3) (tip : w 8 = 9)
    (al : Links (port R (fun i => e (firstPos m 3 i)) (e (lastPos m 3 3))) w) :
    stretch m c w hit (rootAt (m+4)) = Fin.last (m+9) ∧
      Walk (m+4) R (fun i => e (stretch m c w hit i)) := by
  let F := stretch m c w hit
  let E (i j : Fin 10) := R (e (lastPos m 3 i)) (e (firstPos m 3 j))
  have raw : Links E w := links_mono (fun i j h => by
    by_cases z : i=3
    · subst i; simpa [port,E] using h
    · have eq : lastPos m 3 i = firstPos m 3 i := by
        apply Fin.ext; have ne : i.val ≠ 3 := fun q => z (Fin.ext q)
        dsimp [firstPos,lastPos]; change (if i.val<3 then _ else _) = (if i.val≤3 then _ else _)
        split_ifs <;> omega
      simpa [port,E,z,eq] using h) al
  obtain ⟨pg,yg,p23,p34,p45,p56,p67,p78,xb⟩ := raw
  have bridge (a b : Fin 10) (edge : E (w a) (w b)) :
      R (e (F (lastPos m c a))) (e (F (firstPos m c b))) := by
    simpa only [F,stretch_first,stretch_last] using edge
  have step (a b : Fin 10) (lo : 2 ≤ a.val) (hi : a.val < 8) (ab : b.val=a.val+1) :
      E (w a) (w b) := by
    have cases10 : ∀ i j : Fin 10, 2 ≤ i.val → i.val < 8 → j.val=i.val+1 →
        (i=2 ∧ j=3) ∨ (i=3 ∧ j=4) ∨ (i=4 ∧ j=5) ∨ (i=5 ∧ j=6) ∨ (i=6 ∧ j=7) ∨ (i=7 ∧ j=8) := by
      intro i j h₁ h₂ h₃
      simp only [Fin.ext_iff]
      change (i.val=2 ∧ j.val=3) ∨ (i.val=3 ∧ j.val=4) ∨ (i.val=4 ∧ j.val=5) ∨ (i.val=5 ∧ j.val=6) ∨ (i.val=6 ∧ j.val=7) ∨ (i.val=7 ∧ j.val=8)
      omega
    rcases cases10 a b lo hi ab with h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> assumption
  have p0 : lastPos m c 0 = 0 := by apply Fin.ext; change (if 0<c.val then 0 else 0+m) = 0; split_ifs <;> omega
  have p1 : lastPos m c 1 = 1 := by apply Fin.ext; change (if 1<c.val then 1 else 1+m) = 1; split_ifs <;> omega
  have g2 : firstPos m c 2 = 2 := by apply Fin.ext; change (if 2≤c.val then 2 else 2+m) = 2; split_ifs <;> omega
  have x9 : lastPos m c 9 = leafAt (m+4) := by
    apply Fin.ext; change (if 9<c.val then 9 else 9+m) = m+4+5; split_ifs <;> omega
  have b7 : firstPos m c 7 = forkAt (m+4) := by
    apply Fin.ext; change (if 7≤c.val then 7 else 7+m) = m+4+3; split_ifs <;> omega
  have t8 : lastPos m c 8 = rootAt (m+4) := by
    apply Fin.ext; change (if 8<c.val then 8 else 8+m) = m+4+4; split_ifs <;> omega
  refine ⟨?_,p0 ▸ g2 ▸ bridge 0 2 pg,p1 ▸ g2 ▸ bridge 1 2 yg,?_,x9 ▸ b7 ▸ bridge 9 7 xb⟩
  · rw [← t8,stretch_last,tip]; apply Fin.ext; change 9+m=m+9; omega
  · intro i
    rcases step_cases (m:=m) c hc (i.val+2) (by omega) (by omega) with mid|⟨a,b,lo,hi,ab,exitA,enterB⟩
    · apply along R e path
      rw [stretch_inside m c w hit (fromAt i) (by exact mid.1) (by change i.val+2 ≤ c.val+m; omega),
        stretch_inside m c w hit (toAt i) (by change c.val ≤ i.val+3; omega) (by change i.val+3 ≤ c.val+m; omega)]
      change 3+(i.val+3-c.val) = 3+(i.val+2-c.val)+1; omega
    · have source : lastPos m c a = fromAt i := Fin.ext exitA
      have dest : firstPos m c b = toAt i := Fin.ext enterB
      exact source ▸ dest ▸ bridge a b (step a b lo hi ab)

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long
