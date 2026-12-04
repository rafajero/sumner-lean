import Sumner_RepeatLeaf

namespace SumnerLocal.ThreeArmBounds.LeafStep.Iterated
open SinkExtension (Universal)
open StarPacking
open MixedBrooms.Attachment.Turn.Labels

def seed : Pivot.Edges 16 := [(1,0),(1,2),(1,3),(1,4),(1,5),(1,6),
  (7,0),(7,8),(7,9),(7,10),(7,11),(7,12),(13,0),(14,0),(15,0)]

/-- The fifteen original nonsink labels consist of two five-leaf stars
and three isolated predecessors. -/
private abbrev Earlier := Option (Fin 5) ⊕ Fin 3
private def oldForest := ForestBudget.Split (Arc 5 true) (fun _ _ : Fin 3 => False)
private def oldMark : Earlier → Prop := Sum.elim (fun v => v=none) (fun _ => True)
private abbrev Host := Option (Earlier ⊕ Option (Fin 5))
private def oldTree : Host → Host → Prop := StarPacking.Tree oldForest oldMark 5 true none

private instance (k b) : DecidableRel (StarPacking.Arc k b) := by
  rintro (_|i) (_|j) <;> unfold StarPacking.Arc <;> infer_instance

private noncomputable instance decided : DecidableRel oldTree := by
  rintro (_|((i|j)|k)) (_|((l|m)|n)) <;>
    simp only [oldTree,StarPacking.Tree,Sink,ForestBudget.Split,oldForest,oldMark,Mark,Sum.elim] <;> infer_instance

private def old : Fin 16 → Host :=
  ([none,some (.inl (.inl none)),
    some (.inl (.inl (some 0))),some (.inl (.inl (some 1))),some (.inl (.inl (some 2))),
    some (.inl (.inl (some 3))),some (.inl (.inl (some 4))),
    some (.inr none),some (.inr (some 0)),some (.inr (some 1)),some (.inr (some 2)),
    some (.inr (some 3)),some (.inr (some 4)),
    some (.inl (.inr 0)),some (.inl (.inr 1)),some (.inl (.inr 2))] : List Host).get

private theorem oldEdges : ∀ i j, Pivot.edge seed i j ↔ oldTree (old i) (old j) := by decide
private theorem oldInj : Function.Injective old := by decide

/-- Preserve all sixteen labels; every added leaf points into vertex zero. -/
def Enlarged (r : ℕ) : Fin 16 ⊕ Fin r → Fin 16 ⊕ Fin r → Prop
  | .inl i, .inl j => Pivot.edge seed i j
  | .inr _, .inl j => j=0
  | _, _ => False

private noncomputable def widen (r : ℕ) : Host ↪ Option ((Earlier ⊕ Fin r) ⊕ Option (Fin 5)) :=
  Function.Embedding.optionMap (Function.Embedding.sumMap Function.Embedding.inl (Function.Embedding.refl _))

private noncomputable def extra (r : ℕ) : Fin r ↪ Option ((Earlier ⊕ Fin r) ⊕ Option (Fin 5)) :=
  (Function.Embedding.inr.trans Function.Embedding.inl).trans Function.Embedding.some

private theorem different (r : ℕ) (u : Host) (v : Fin r) : widen r u ≠ extra r v := by
  rintro h
  rcases u with _|(u|u) <;> cases h

private theorem kept (r : ℕ) (u v : Host) (h : oldTree u v) :
    StarPacking.Tree (ForestBudget.Split oldForest (fun _ _ : Fin r => False)) (Sum.elim oldMark (fun _ => True))
      5 true none (widen r u) (widen r v) := by
  rcases u with _|(u|u) <;> rcases v with _|(v|v) <;> exact h

theorem any_number (r : ℕ) : Universal (Enlarged r) (2*(16+r)-2) := by
  have trivialForest : Universal (fun _ _ : Fin 3 => False) 3 := by
    intro V _ R _ room
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin 3)≤Fintype.card V by simpa)
    exact ⟨f,fun _ _ h => h.elim⟩
  have budget : Universal oldForest (Fintype.card Earlier+1) := by
    intro V _ R ht room
    apply ForestBudget.pack (D:=Arc 5 true) (E:=fun _ _ : Fin 3 => False) (a:=10) (b:=3)
      (by exact @star_bound 5 true) (by exact @trivialForest) R ht
    simpa [Earlier] using room
  intro V _ R ht room
  obtain ⟨g,edges⟩ := repeat_at_sink oldForest oldMark 5 true none (by exact @budget) (by decide)
    (by decide) r R ht (by simp only [Earlier,Fintype.card_sum,Fintype.card_option,Fintype.card_fin]; omega)
  let f := combine ((⟨old,oldInj⟩ : Fin 16 ↪ Host).trans (widen r)) (extra r) (fun i j => different r (old i) j)
  refine ⟨f.trans g,?_⟩
  rintro (i|i) (j|j) h
  · exact edges _ _ (kept r _ _ ((oldEdges _ _).mp h))
  · exact h.elim
  · change j=0 at h; subst j
    exact edges (extra r i) (widen r (old 0)) True.intro
  · exact h.elim

end SumnerLocal.ThreeArmBounds.LeafStep.Iterated
