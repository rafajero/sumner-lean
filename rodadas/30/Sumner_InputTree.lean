import Sumner_OneFork

namespace SumnerLocal.ThreeArmBounds
open MixedBrooms
open scoped Classical

/-- An ordinary finite rooted tree presented on the caller's vertex type.
Ranking decreases along each parent edge. The orientation is exactly D. -/
structure Rooting {W : Type} (D : W → W → Prop) where
  root : W
  parent : W → W
  rank : W → ℕ
  fixed : parent root=root
  before : ∀ x, x≠root → rank (parent x)<rank x
  underlying : ∀ u v, (D u v ∨ D v u) ↔
    (v≠root ∧ parent v=u) ∨ (u≠root ∧ parent u=v)
  asymmetric : ∀ u v, D u v → ¬ D v u

namespace Rooting
variable {W V : Type} [Fintype W] [Fintype V] {D : W → W → Prop}

noncomputable def signed (a : Rooting D) : SignedTree :=
  ⟨Plan.fromParent a.root a.parent a.rank a.fixed a.before,fun y => decide (D (a.parent y) y)⟩

theorem arcs_iff (a : Rooting D) (u v : W) : a.signed.Arc u v ↔ D u v := by
  classical
  change ((v≠a.root ∧ a.parent v=u ∧ decide (D (a.parent v) v)=true) ∨
    (u≠a.root ∧ a.parent u=v ∧ decide (D (a.parent u) u)=false)) ↔ _
  simp only [decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · rintro (⟨_,eq,h⟩|⟨nu,eq,h⟩)
    · exact eq ▸ h
    · have either := (a.underlying u v).mpr (Or.inr ⟨nu,eq⟩)
      exact either.resolve_right (eq ▸ h)
  · intro uv
    rcases (a.underlying u v).mp (Or.inl uv) with ⟨nv,eq⟩|⟨nu,eq⟩
    · exact Or.inl ⟨nv,eq,eq ▸ uv⟩
    · exact Or.inr ⟨nu,eq,eq ▸ a.asymmetric u v uv⟩

theorem signed_source (a : Rooting D) (source : ∀ y, ¬D y a.root) : a.signed.Source := by
  intro x nr eq
  change a.parent x=a.root at eq
  have either := (a.underlying a.root x).mpr (Or.inl ⟨nr,eq⟩)
  change decide (D (a.parent x) x)=true
  rw [decide_eq_true_eq,eq]; exact either.resolve_right (source x)

theorem back_iff (a : Rooting D) (p x : W) : a.signed.Back p x ↔
    x≠a.root ∧ a.parent x=p ∧ D x p := by
  change (x≠a.root ∧ a.parent x=p ∧ decide (D (a.parent x) x)=false) ↔ _
  simp only [decide_eq_false_iff_not]
  constructor
  · rintro ⟨nr,eq,neg⟩
    exact ⟨nr,eq,((a.underlying x p).mpr (Or.inr ⟨nr,eq⟩)).resolve_right (eq ▸ neg)⟩
  · rintro ⟨nr,eq,arc⟩; exact ⟨nr,eq,eq ▸ a.asymmetric _ _ arc⟩

/-- Cutoff for a given adjacency relation on its original labels. -/
theorem paths_on (a : Rooting D) (source : ∀ y, ¬D y a.root)
    (single : ∀ p u v, u≠a.root → a.parent u=p → D u p →
      v≠a.root → a.parent v=p → D v p → u=v)
    (n2 : 2≤Fintype.card W) (R : V → V → Prop) (ht : Tournament R)
    (room : 2*Fintype.card W-2≤Fintype.card V) :
    ∃ f : W ↪ V, ∀ u v, D u v → R (f u) (f v) := by
  have paths : a.signed.Paths := by
    intro p u v bu bv
    obtain ⟨nu,pu,du⟩ := (a.back_iff _ _).mp bu
    obtain ⟨nv,pv,dv⟩ := (a.back_iff _ _).mp bv
    exact single _ _ _ nu pu du nv pv dv
  obtain ⟨f,arcs⟩ := a.signed.paths_sumner (a.signed_source source) paths n2 R ht room
  exact ⟨f,fun u v uv => arcs u v ((a.arcs_iff _ _).mpr uv)⟩

/-- Reversal transports any universal bound back to the original orientation. -/
theorem by_reversal (N : ℕ)
    (dual : ∀ {U : Type} [Fintype U] (E : U → U → Prop), Tournament E → N≤Fintype.card U →
      ∃ f : W ↪ U, ∀ u v, D v u → E (f u) (f v))
    (R : V → V → Prop) (ht : Tournament R) (room : N≤Fintype.card V) :
    ∃ f : W ↪ V, ∀ u v, D u v → R (f u) (f v) := by
  obtain ⟨f,good⟩ := dual (fun x y => R y x) (tournament_reverse ht) room
  exact ⟨f,fun u v uv => good v u uv⟩

end Rooting
end SumnerLocal.ThreeArmBounds
