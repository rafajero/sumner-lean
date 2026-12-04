import Sumner_InteriorFamilies

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long
open Finset Graft Tail

/-- Positions 0,1 feed g at 2. The spine runs from 2 through tip d+4.
The final label d+5 is the leaf entering the second junction at d+3. -/
noncomputable abbrev idx (d a : ℕ) (h : a < d+6) : Fin (d+6) := ⟨a,h⟩
noncomputable abbrev forkAt (d : ℕ) : Fin (d+6) := idx d (d+3) (by omega)
noncomputable abbrev rootAt (d : ℕ) : Fin (d+6) := idx d (d+4) (by omega)
noncomputable abbrev leafAt (d : ℕ) : Fin (d+6) := idx d (d+5) (by omega)
noncomputable abbrev fromAt {d : ℕ} (i : Fin (d+2)) := idx d (i.val+2) (by omega)
noncomputable abbrev toAt {d : ℕ} (i : Fin (d+2)) := idx d (i.val+3) (by omega)

noncomputable def family (d : ℕ) : Window (d+3) :=
  ⟨[(0,2),(1,2)] ++ List.ofFn (fun i : Fin (d+2) => (fromAt i,toAt i)) ++ [(leafAt d,forkAt d)],
    rootAt d,by simp⟩

def Walk {V : Type} (d : ℕ) (R : V → V → Prop) (f : Fin (d+6) → V) : Prop :=
  R (f 0) (f 2) ∧ R (f 1) (f 2) ∧
  (∀ i : Fin (d+2), R (f (fromAt i)) (f (toAt i))) ∧ R (f (leafAt d)) (f (forkAt d))

theorem fits_iff {V : Type} {d : ℕ} {R : V → V → Prop} {f : Fin (d+6) → V} :
    Fits (family d) R f ↔ Walk d R f := by
  constructor
  · intro h
    exact ⟨h _ _ (by simp [family]),h _ _ (by simp [family]),fun i => h _ _ (by
      simp only [family,List.mem_append,List.mem_ofFn]; exact Or.inl (Or.inr ⟨i,rfl⟩)),
      h _ _ (by simp [family])⟩
  · rintro ⟨pg,yg,arcs,xb⟩ i j h
    simp only [family,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ofFn,Prod.mk.injEq] at h
    rcases h with ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨u,eq⟩)|⟨rfl,rfl⟩
    · exact pg
    · exact yg
    · cases eq; exact arcs u
    · exact xb

theorem upstream (d : ℕ) : Upstream (family d) := by
  intro a h i
  obtain ⟨pg,yg,al,xb⟩ := fits_iff.mp h
  have ascend (j : ℕ) (hj : 2 ≤ j) (jend : j ≤ d+4) :
      a (idx d j (by omega)) ≤ a (rootAt d) := by
    let gap := d+4-j
    have claim : ∀ z (v : ℕ) (_ : 2 ≤ v) (h₂ : v ≤ d+4) (_ : v+z=d+4),
        a (idx d v (by omega)) ≤ a (rootAt d) := by
      intro z; induction z with
      | zero =>
        intro v _ _ eq
        have e : v=d+4 := by omega
        subst v; exact le_rfl
      | succ z ih =>
        intro v h₁ h₂ eq
        have step := al ⟨v-2,by omega⟩
        have ar : a (idx d v (by omega)) < a (idx d (v+1) (by omega)) := by
          convert step using 2 <;> apply Fin.ext <;> simp <;> omega
        exact ar.le.trans (ih (v+1) (by omega) (by omega) (by omega))
    exact claim gap j hj jend (by dsimp [gap]; omega)
  change a i ≤ a (rootAt d)
  by_cases z : i=0
  · subst i; exact pg.le.trans (ascend 2 (by omega) (by omega))
  by_cases o : i=1
  · subst i; exact yg.le.trans (ascend 2 (by omega) (by omega))
  by_cases x : i=leafAt d
  · subst i; exact xb.le.trans (ascend (d+3) (by omega) (by omega))
  have hz : i.val ≠ 0 := fun e => z (Fin.ext e)
  have ho : i.val ≠ 1 := fun e => o (Fin.ext e)
  have hx : i.val ≠ d+5 := fun e => x (Fin.ext e)
  exact ascend i.val (by omega) (by omega)

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long
