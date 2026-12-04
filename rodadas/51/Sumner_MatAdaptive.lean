import Sumner_CrossingPivots
import Sumner_RepeatLeaf

namespace SumnerLocal.ThreeArmBounds.AdaptiveReserve.MatCase
open MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels

/-- Mat's adaptive-packing record c16-223998902, with its original labels. -/
def seed : Pivot.Edges 16 := [(0,1),(0,9),(2,1),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),
  (10,9),(11,9),(12,9),(13,9),(14,9),(15,9)]

def Enlarged (r : ℕ) : Fin 16 ⊕ Fin r → Fin 16 ⊕ Fin r → Prop
  | .inl i,.inl j => Pivot.edge seed i j
  | .inr _,.inl j => j=9
  | _,_ => False

private abbrev U := Option (Fin 7)
private abbrev Raw (W : Type) := Bool ⊕ (U ⊕ W)
private def empty (W : Type) : W → W → Prop := fun _ _ => False
private def encode {W : Type} : Raw W → Nodes (Parts U W)
  | .inl b => .inl b
  | .inr (.inl u) => .inr ⟨false,u⟩
  | .inr (.inr w) => .inr ⟨true,w⟩
private def decode {W : Type} : Nodes (Parts U W) → Raw W
  | .inl b => .inl b
  | .inr ⟨false,u⟩ => .inr (.inl u)
  | .inr ⟨true,w⟩ => .inr (.inr w)
private theorem encode_inj (W : Type) : Function.Injective (@encode W) := by
  apply Function.LeftInverse.injective (g:=decode)
  rintro (i|(u|w)) <;> rfl

private def model (W : Type) (u v : Raw W) :=
  Arc sides (bodies (StarPacking.Arc 7 true) (empty W)) (encode u) (encode v)

private def old : Fin 16 → Raw (Fin 6) :=
  ([.inl false,.inr (.inl (some 0)),.inr (.inl none),
    .inr (.inl (some 1)),.inr (.inl (some 2)),.inr (.inl (some 3)),
    .inr (.inl (some 4)),.inr (.inl (some 5)),.inr (.inl (some 6)),.inl true,
    .inr (.inr 0),.inr (.inr 1),.inr (.inr 2),.inr (.inr 3),.inr (.inr 4),
    .inr (.inr 5)] : List (Raw (Fin 6))).get

private theorem old_inj : Function.Injective old := by decide
private theorem old_edges : ∀ i j, Pivot.edge seed i j → model (Fin 6) (old i) (old j) := by
  intro i j h
  simp only [Pivot.edge,seed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals obtain ⟨rfl,rfl⟩ := h; first | exact ⟨rfl,rfl⟩ | rfl

private def widen (r : ℕ) : Raw (Fin 6) ↪ Raw (Fin 6 ⊕ Fin r) :=
  Function.Embedding.sumMap (Function.Embedding.refl _)
    (Function.Embedding.sumMap (Function.Embedding.refl _) Function.Embedding.inl)
private def extra (r : ℕ) : Fin r ↪ Raw (Fin 6 ⊕ Fin r) :=
  (Function.Embedding.inr.trans Function.Embedding.inr).trans Function.Embedding.inr

private theorem apart (r : ℕ) (u : Raw (Fin 6)) (v : Fin r) : widen r u ≠ extra r v := by
  rcases u with i|(i|i) <;> intro h <;> cases h
private theorem kept (r : ℕ) (u v : Raw (Fin 6)) (h : model (Fin 6) u v) :
    model (Fin 6 ⊕ Fin r) (widen r u) (widen r v) := by
  rcases u with i|(u|u) <;> rcases v with j|(v|v) <;> exact h

private theorem isolated (W : Type) [Fintype W] : Universal (empty W) (Fintype.card W) := by
  intro V _ R _ room
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le room
  exact ⟨f,fun _ _ h => h.elim⟩

/-- Arbitrarily many extra predecessors of vertex nine, in every tournament
of at least twice the tree order minus two. -/
theorem any_number (r : ℕ) : Universal (Enlarged r) (2*(16+r)-2) := by
  let W := Fin 6 ⊕ Fin r
  have full : Universal (Arc sides (bodies (StarPacking.Arc 7 true) (empty W))) (2*(15+r)) := by
    apply two_forests _ _ 14 (Fintype.card W) (15+r) (by exact @StarPacking.star_bound 7 true)
      (by exact @isolated W _) (by omega) (by omega)
    simp only [W,Fintype.card_option,Fintype.card_sum,Fintype.card_fin]; omega
  let f := combine ((⟨old,old_inj⟩ : Fin 16 ↪ Raw (Fin 6)).trans (widen r)) (extra r)
    (fun i v => apart r (old i) v)
  have arrows (i j) (h : Enlarged r i j) : model W (f i) (f j) := by
    rcases i with i|v <;> rcases j with j|w
    · exact kept r _ _ (old_edges i j h)
    · exact h.elim
    · change j=9 at h; subst j; exact ⟨rfl,rfl⟩
    · exact h.elim
  intro V _ R ht room
  apply ForestBudget.transport (D:=Enlarged r) (E:=Arc sides (bodies (StarPacking.Arc 7 true) (empty W)))
    (f.trans ⟨encode,encode_inj W⟩) arrows (by exact @full) R ht
  omega

theorem original_in_30 : Universal (Pivot.edge seed) 30 := by
  intro V _ R ht room
  exact ForestBudget.transport (D:=Pivot.edge seed) (E:=Enlarged 0) Function.Embedding.inl
    (fun _ _ h => h) (by exact @any_number 0) R ht room

/-- Adding the labelled arc 16→9 gives the order-17 test case. -/
theorem extension_in_32 : Universal (LeafStep.Child (Pivot.edge seed) 9 false) 32 := by
  let f : Option (Fin 16) → Fin 16 ⊕ Fin 1 := fun i => i.elim (.inr 0) Sum.inl
  have edges (i j) (h : LeafStep.Child (Pivot.edge seed) 9 false i j) :
      Enlarged 1 (f i) (f j) := by
    rcases i with _|i <;> rcases j with _|j
    · exact h.elim
    · exact h.1
    · cases h.2
    · exact h
  intro V _ R ht room
  exact ForestBudget.transport (D:=LeafStep.Child (Pivot.edge seed) 9 false) (E:=Enlarged 1)
    ⟨f,by decide⟩ edges (by exact @any_number 1) R ht room

end SumnerLocal.ThreeArmBounds.AdaptiveReserve.MatCase
