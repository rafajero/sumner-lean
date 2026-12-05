import Sumner_FourVertexPath

namespace SumnerLocal.ThreeArmBounds.Pivot.FourVertexPath
open MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open PendantPivot

def old {X : Type} (r t : ℕ) (v : X) : (X ⊕ Fin t) ⊕ Fin (r+1) := .inl (.inl v)

def four {X : Type} (l : Fin 3 ↪ X) (r t : ℕ) : Fin 4 ↪ ((X ⊕ Fin t) ⊕ Fin (r+1)) where
  toFun := Fin.lastCases (.inr 0) (fun j => old r t (l j))
  inj' := by
    intro k j
    cases k using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [old,l.injective.eq_iff]

private theorem marks {X : Type} (D : X → X → Prop) (p : X) (dir : Bool) (l : Fin 3 ↪ X)
    (hp : ∀ i,p≠l i) (edge : ∀ i, orient D (!dir) p (l i)) (r t : ℕ) (j : Fin 4) :
    old r t p ≠ four l r t j ∧
    orient (Growth D p dir (r+1) t) (!dir) (old r t p) (four l r t j) := by
  cases j using Fin.lastCases with
  | last => cases dir <;> simp [four,old,Growth,LeafTransfer.Add,orient]
  | cast j =>
    have h := edge j
    cases dir <;> simp_all [four,old,Growth,LeafTransfer.Add,orient]

/-- The three marked labels and a new fourth leaf form the path. The other
r opposite leaves and t forward leaves are kept at their original pivot. -/
def GrowthPath {X : Type} (D : X → X → Prop) (p : X) (dir : Bool) (l : Fin 3 ↪ X)
    (q : Equiv.Perm (Fin 4)) (root : Fin 4) (word : Word) (r t : ℕ) :=
  Replace (Growth D p dir (r+1) t) (old r t p) (!dir) (q.toEmbedding.trans (four l r t)) root (Path word)

theorem inherits {X : Type} (D : X → X → Prop) (p : X) (dir : Bool) (l : Fin 3 ↪ X)
    (hp : ∀ i,p≠l i) (edge : ∀ i, orient D (!dir) p (l i))
    (q : Equiv.Perm (Fin 4)) (root : Fin 4) (word : Word) (r t M : ℕ)
    (bound : Universal (Growth D p dir (r+1) t) M) : Universal (GrowthPath D p dir l q root word r t) M := by
  intro V _ R ht size
  apply exchange _ _ _ (q.toEmbedding.trans (four l r t)) (fun j => (marks D p dir l hp edge r t (q j)).2)
    _ root (Path word) (fun P law => spanning P law word) (by exact @bound) R ht size
  rintro ⟨j,h⟩
  exact (marks D p dir l hp edge r t (q j)).1 h.symm

end SumnerLocal.ThreeArmBounds.Pivot.FourVertexPath
