import Sumner_LeafTrials
import Sumner_IteratedSink

namespace SumnerLocal.ThreeArmBounds.LeafStep
open SinkExtension
open MixedBrooms.Attachment.Graft

/-- The family for arbitrarily many extra leaves uses the published seed. -/
theorem same_seed : Iterated.seed=Pivot.LeafTrials.seed16 := rfl

private noncomputable instance childDec {n : ℕ} (B : Pivot.Edges n) (p : Fin n) (b : Bool) :
    DecidableRel (Child (Pivot.edge B) p b) := by
  rintro (_|i) (_|j) <;> unfold Child <;> infer_instance

noncomputable def next_label : Option (Fin 16) → Fin 17 := fun i => i.elim (Fin.last 16) Fin.castSucc

theorem next_labels : Function.Bijective next_label := ⟨by decide,by decide⟩

/-- The second test starts precisely at the extension with the arc 16 → 0. -/
theorem next_edges : ∀ u v, Child (Pivot.edge Pivot.LeafTrials.seed16) 0 false u v ↔
    Pivot.edge Pivot.LeafTrials.seed17 (next_label u) (next_label v) := by decide

theorem neighbor_at_17 (p : Fin 16) (b : Bool) {V : Type} [Fintype V]
    (R : V → V → Prop) (ht : MixedBrooms.Tournament R) (room : 32≤Fintype.card V) :
    ∃ f : Fin 16 ↪ V, (∀ i j,Pivot.edge Pivot.LeafTrials.seed16 i j → R (f i) (f j)) ∧
      ∃ z, (∀ i,z≠f i) ∧ orient R b (f p) z :=
  free_neighbor (Pivot.LeafTrials.extensions16 p b R ht room)

theorem neighbor_at_18 (p : Fin 17) (b : Bool) {V : Type} [Fintype V]
    (R : V → V → Prop) (ht : MixedBrooms.Tournament R) (room : 34≤Fintype.card V) :
    ∃ f : Fin 17 ↪ V, (∀ i j,Pivot.edge Pivot.LeafTrials.seed17 i j → R (f i) (f j)) ∧
      ∃ z, (∀ i,z≠f i) ∧ orient R b (f p) z :=
  free_neighbor (Pivot.LeafTrials.extensions17 p b R ht room)

end SumnerLocal.ThreeArmBounds.LeafStep
