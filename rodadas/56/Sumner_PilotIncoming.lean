import Sumner_PilotPruned
import Sumner_PureLeafTransfer

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotIncoming
open Finset MixedBrooms SinkExtension LeafTransfer

/-- Each new leaf points into the original vertex zero of c16-028385219. -/
abbrev Family (r : ℕ) := LeafTransfer.Add (edge PortPilot.seed) 0 false r

private abbrev Core := edge PilotPruned.core
private abbrev Forest := edge PilotPruned.forest
private def afterRoot : Fin 15 → Option (Fin 14) := Fin.cases none some
private instance decModel {U : Type} {G : U → U → Prop} [DecidableRel G] (b : Bool) :
    DecidableRel (Model G b) := by
  rintro (_|i) (_|j) <;> unfold Model <;> infer_instance
private instance decAdd {U : Type} [DecidableEq U] {G : U → U → Prop} [DecidableRel G]
    (p : U) (b : Bool) (t : ℕ) : DecidableRel (LeafTransfer.Add G p b t) := by
  rintro (i|i) (j|j) <;> unfold LeafTransfer.Add <;> infer_instance

private def cut : Cut Core 0 false Forest := ⟨⟨afterRoot,by decide⟩,rfl,by decide⟩
private noncomputable def keep : Finset (Fin 15) := {0,1,8}
private theorem safe : ∀ i∈keep,i=0 ∨ Core 0 i := by decide

private noncomputable def oldLabel : Fin 16 ↪ Fin 15 ⊕ Fin 1 :=
  ⟨([.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,
     .inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inr 0] : List _).get,by decide⟩
private theorem oldEdges : ∀ u v,edge PortPilot.seed u v →
    LeafTransfer.Add Core 0 false 1 (oldLabel u) (oldLabel v) := by decide

/-- Reserve slot zero for old label 15. The additional r leaves use slots 1 to r. -/
private noncomputable def joinLeaves {X : Type} (r : ℕ) : (X ⊕ Fin 1) ⊕ Fin r ↪ X ⊕ Fin (r+1) :=
  ⟨fun x => match x with
    | .inl (.inl i) => .inl i
    | .inl (.inr _) => .inr 0
    | .inr j => .inr j.succ,
   by rintro ((i|i)|i) ((j|j)|j) h <;> simp_all
      · exact Subsingleton.elim _ _
      · exact (Fin.succ_ne_zero j) h.symm
      · exact (Fin.succ_ne_zero i) h⟩

private theorem join_edges {X : Type} (G : X → X → Prop) (p : X) (r : ℕ)
    (u v : (X ⊕ Fin 1) ⊕ Fin r)
    (h : LeafTransfer.Add (LeafTransfer.Add G p false 1) (.inl p) false r u v) :
    LeafTransfer.Add G p false (r+1) (joinLeaves r u) (joinLeaves r v) := by
  rcases u with (i|i)|i <;> rcases v with (j|j)|j <;>
    simp [LeafTransfer.Add,joinLeaves] at h ⊢ <;> exact h

theorem all_counts (r : ℕ) : Universal (Family r) (2*(16+r)-2) := by
  intro V _ R ht room
  cases r with
  | zero =>
    obtain ⟨f,arcs⟩ := PortPilot.pilot R ht room
    let code : Fin 16 ⊕ Fin 0 → Fin 16 := Sum.elim id Fin.elim0
    refine ⟨(⟨code,by decide⟩ : _ ↪ _).trans f,?_⟩
    rintro (i|i) (j|j) h
    · exact arcs i j h
    · exact j.elim0
    · exact i.elim0
    · exact i.elim0
  | succ k =>
    let t := k+1
    let lift := Function.Embedding.sumMap oldLabel (Function.Embedding.refl (Fin t))
    have large : Universal (LeafTransfer.Add Core 0 false (t+1)) (2*(16+t)-2) := by
      intro W _ H law size
      apply transfer cut (by exact @PilotPruned.core_bound) (by exact @PilotPruned.forest_bound)
        keep safe (t+1) _ (by dsimp [t]; omega) _ H law size
      rw [Fintype.card_fin,show keep.card=3 by decide]; dsimp [t]; omega
    obtain ⟨f,arcs⟩ := large R ht room
    refine ⟨(lift.trans (joinLeaves t)).trans f,?_⟩
    intro u v h
    exact arcs _ _ (join_edges Core 0 t _ _ (map_arrows oldLabel
      (show oldLabel 0=Sum.inl 0 from rfl) oldEdges false t u v h))

end SumnerLocal.ThreeArmBounds.Pivot.PilotIncoming
