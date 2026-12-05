import Sumner_PathSavingsCatalogue
import Sumner_SingleBranchCases

namespace SumnerLocal.ThreeArmBounds.Pivot.FourVertexPath
open MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open PendantPivot

private noncomputable abbrev base (i : Fin 121) := SingleBranchCases.catalog.get i
private abbrev leaves (i : Fin 121) := (ForkSavings.catalogue.get i).leaves

set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

/-- The original three labels are pendant neighbours, as verified on the edge
lists of round 62. The fourth label is the first added leaf on that same side. -/
theorem original_marks : ∀ i : Fin 121, ∀ j : Fin 3,
    (base i).p ≠ leaves i j ∧
    orient (edge (base i).G) (!(base i).outgoing) (base i).p (leaves i j) ∧
    (base i).G.all (fun e => decide ((e.1=leaves i j ∨ e.2=leaves i j) →
      e.1=(base i).p ∨ e.2=(base i).p)) = true := by
  unfold orient
  decide

/-- The four lifted labels can be assigned to the path in any order, and any
path vertex may be attached to the pivot. The resulting tree has 17+r+t vertices. -/
noncomputable def Tree (i : Fin 121) (q : Equiv.Perm (Fin 4)) (root : Fin 4) (word : Word) (r t : ℕ) :=
  GrowthPath (edge (base i).G) (base i).p (base i).outgoing (leaves i) q root word r t

theorem order (r t : ℕ) : Fintype.card ((Fin 16 ⊕ Fin t) ⊕ Fin (r+1)) = 17+r+t := by
  simp
  omega

theorem at_cost (i : Fin 121) (q : Equiv.Perm (Fin 4)) (root : Fin 4) (word : Word) (r t : ℕ) :
    Universal (Tree i q root word r t) (29+2*(r+1)+2*t+(base i).cost (r+1) t) := by
  intro V _ R ht room
  exact inherits (edge (base i).G) (base i).p (base i).outgoing (leaves i)
    (fun j => (original_marks i j).1) (fun j => (original_marks i j).2.1)
    q root word r t _ (by intro U _ S law size; exact SingleBranchCases.pointwise i (r+1) t S law size) R ht room

theorem strong_site_count :
    (Finset.univ.filter (fun i : Fin 121 => (base i).cap=0)).card=70 :=
  SingleBranchCases.site_counts.2

theorem all_121 (i : Fin 121) (q : Equiv.Perm (Fin 4)) (root : Fin 4) (word : Word) (r t : ℕ) :
    Universal (Tree i q root word r t) (32+2*r+2*t) := by
  have cap : ∀ j : Fin 121,(base j).cap≤1 := by decide
  intro V _ R ht room
  exact at_cost i q root word r t R ht (by have := (base i).bounded (r+1) t; have := cap i; omega)

theorem strong (i : Fin 121) (zero : (base i).cap=0) (q : Equiv.Perm (Fin 4))
    (root : Fin 4) (word : Word) (r t : ℕ) : Universal (Tree i q root word r t) (31+2*r+2*t) := by
  intro V _ R ht room
  exact at_cost i q root word r t R ht (by have := (base i).bounded (r+1) t; omega)

/-- The two catalogues store the same original labelled tree and pivot at each index. -/
theorem agree : ∀ i : Fin 121, (base i).G=(ForkSavings.catalogue.get i).base ∧
    (base i).p=(ForkSavings.catalogue.get i).pivot ∧ (base i).outgoing=(ForkSavings.catalogue.get i).outgoing := by
  decide

theorem strong_at_threshold (i : Fin 121) (q : Equiv.Perm (Fin 4)) (root : Fin 4) (word : Word)
    (r t : ℕ) (fit : (ForkSavings.catalogue.get i).improved≤t) :
    Universal (Tree i q root word r t) (28+2*r+2*t) := by
  unfold Tree
  rw [(agree i).1,(agree i).2.1,(agree i).2.2]
  exact at_threshold i q root word r t fit

end SumnerLocal.ThreeArmBounds.Pivot.FourVertexPath
