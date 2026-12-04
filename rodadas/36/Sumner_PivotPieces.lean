import Sumner_ScoreSearch
import Sumner_SevenSkeleton

namespace SumnerLocal.ThreeArmBounds.Pivot
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

/-- If the union covers one entire feasible degree window, a score-selection
lemma avoids enumerating possible sequences. -/
theorem by_window {X K : Type} {T : X → X → Prop} (P : K → Rule T) (M a b : ℕ)
    (room : (2*a-1)+(2*b-1)<M)
    (hit : ∀ z : Fin M, b≤z.val → z.val+a<M → ∃ k,
      (P k).outgoing ≤ z.val ∧ z.val+(P k).incoming < M) : Universal T M := by
  apply of_exact
  intro R ht
  obtain ⟨y,_,hi,ho⟩ := Attachment.degrees_on R ht univ a b (by simpa using room)
  have total := RootDegrees.degree_total R ht y
  rw [Fintype.card_fin] at total
  change a≤(nb (rev R) y).card at hi
  change b≤(nb R y).card at ho
  obtain ⟨k,one,two⟩ := hit ⟨(nb R y).card,by omega⟩ ho (by dsimp; omega)
  exact (P k).realize R ht y (by dsimp at two; omega) one

abbrev Edges (n : ℕ) := List (Fin n × Fin n)
def edge {n} (G : Edges n) (u v : Fin n) := (u,v) ∈ G
instance {n} (G : Edges n) : DecidableRel (edge G) := fun u v => by unfold edge; infer_instance

instance {a b} (L : Edges a) (R : Edges b) : DecidableRel (ForestBudget.Split (edge L) (edge R)) := by
  rintro (u|u) (v|v) <;> unfold ForestBudget.Split <;> infer_instance

instance {a b} (L : Edges a) (R : Edges b) : DecidableRel (Arc (edge L) (edge R)) := by
  rintro (u|u|z) (v|v|t) <;> unfold Arc <;> infer_instance

/-- Directed spanning paths, including empty and singleton forests. -/
theorem line (n : ℕ) : Universal (fun u v : Fin n => u.val+1=v.val) n := by
  apply of_exact
  intro R ht
  cases n with
  | zero => exact ⟨Function.Embedding.refl _,fun u => u.elim0⟩
  | succ m =>
    cases m with
    | zero =>
      exact ⟨Function.Embedding.refl _,fun u v h => by omega⟩
    | succ k =>
      obtain ⟨f,_,next⟩ := SecondSite.path_on_marks R ht univ k (by simp)
      refine ⟨f,fun u v h => ?_⟩
      let j : Fin (k+1) := ⟨u.val,by omega⟩
      have left : j.castSucc=u := Fin.ext rfl
      have right : j.succ=v := Fin.ext h
      simpa only [left,right] using next j

theorem linear {n} (G : Edges n) (r : Fin n → Fin n)
    (inj : ∀ u v, r u=r v → u=v)
    (ok : ∀ u v, edge G u v → (r u).val+1=(r v).val) : Universal (edge G) n := by
  intro V _ R ht room
  exact ForestBudget.transport ⟨r,inj⟩ ok (by exact @line n) R ht room

theorem combine_pieces {n a b} (G : Edges n) (L : Edges a) (R : Edges b)
    (r : Fin n → Fin a ⊕ Fin b) (p q : ℕ)
    (left : Universal (edge L) p) (right : Universal (edge R) q)
    (inj : ∀ u v, r u=r v → u=v)
    (ok : ∀ u v, edge G u v → ForestBudget.Split (edge L) (edge R) (r u) (r v)) :
    Universal (edge G) (max p (a+q)) := by
  intro V _ H ht room
  apply ForestBudget.transport ⟨r,inj⟩ ok _ H ht room
  intro Z _ S hz count
  apply ForestBudget.pack (D := edge L) (E := edge R) (a := p) (b := q)
    (by exact @left) (by exact @right) S hz
  simpa using count

def labelled_rule {n a b} (G : Edges n) (L : Edges a) (R : Edges b)
    (r : Fin n → Fin a ⊕ (Fin b ⊕ Unit)) (p q : ℕ)
    (left : Universal (edge L) p) (right : Universal (edge R) q)
    (inj : ∀ u v, r u=r v → u=v)
    (ok : ∀ u v, edge G u v → Arc (edge L) (edge R) (r u) (r v)) : Rule (edge G) :=
  from_forests ⟨r,inj⟩ ok p q (by exact @left) (by exact @right)

end SumnerLocal.ThreeArmBounds.Pivot
