import Sumner_PacketEmbedding

namespace SumnerLocal.ThreeArmBounds.SinkExtension
open Finset MixedBrooms
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

abbrev Embeds {U V : Type} (D : U → U → Prop) (R : V → V → Prop) :=
  ∃ f : U ↪ V, ∀ u v, D u v → R (f u) (f v)

def Universal {U : Type} (D : U → U → Prop) (N : ℕ) := ∀ {V : Type} [Fintype V]
  (R : V → V → Prop), Tournament R → N ≤ Fintype.card V → Embeds D R

abbrev Vertex (U : Type) (b : ℕ) := U ⊕ (Fin b ⊕ Unit)
def Arc {U : Type} (D : U → U → Prop) (attach : U → Prop) (b : ℕ) :
    Vertex U b → Vertex U b → Prop
  | .inl u, .inl v => D u v
  | .inl u, .inr (.inr _) => attach u
  | .inr (.inl _), .inr (.inr _) => True
  | _, _ => False

theorem order (U : Type) [Fintype U] (b : ℕ) :
    Fintype.card (Vertex U b)=Fintype.card U+b+1 := by simp [Vertex,Nat.add_assoc]

noncomputable def point {V : Type} (v : V) : Unit ↪ V := ⟨fun _ => v,fun _ _ _ => Subsingleton.elim _ _⟩

noncomputable def labels {V : Type} (S : Finset V) {b : ℕ} (size : S.card=b) : Fin b ↪ V :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans size)).symm.toEmbedding.trans
    (Function.Embedding.subtype _)

theorem labels_mem {V : Type} (S : Finset V) {b : ℕ} (size : S.card=b) (i : Fin b) :
    labels S size i ∈ S := ((Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans size)).symm i).property

/-- Embed the old graph in the predecessors of y. Exactly its actual image
is removed before assigning the b new leaves. Any marked old vertices may
send an arc to y. Marking one vertex preserves the underlying tree. -/
theorem at_sink {U V : Type} [Fintype U] [Fintype V] (D : U → U → Prop) (attach : U → Prop)
    (b : ℕ) (R : V → V → Prop) (ht : Tournament R) (y : V)
    (body : Embeds D (fun u v : (↑(nb (rev R) y) : Type) => R u.val v.val))
    (room : Fintype.card U+b ≤ (nb (rev R) y).card) : Embeds (Arc D attach b) R := by
  classical
  let S := nb (rev R) y
  obtain ⟨old,arc⟩ := body
  let f : U ↪ V := old.trans (Function.Embedding.subtype _)
  let used := univ.map f
  have hit (u : U) : f u ∈ used := mem_map.mpr ⟨u,mem_univ _,rfl⟩
  have allIn : used ⊆ S := by
    intro t m; obtain ⟨u,_,rfl⟩ := mem_map.mp m; exact (old u).property
  have size : used.card=Fintype.card U := by simp [used]
  have spare : b ≤ (S \ used).card := by
    rw [card_sdiff allIn,size]; change Fintype.card U+b ≤ S.card at room; omega
  obtain ⟨I,free,ci⟩ := le_card_iff_exists_subset_card.mp spare
  let l := labels I ci
  have fresh (i : Fin b) := mem_sdiff.mp (free (labels_mem I ci i))
  have toY {t : V} (ts : t ∈ S) : R t y := (mem_nb (rev R) y t).mp ts
  let newPart := combine l (point y) (fun i _ => ((ht _ _).mp (toY (fresh i).1)).1)
  let g := combine f newPart (by
    rintro u (i|_)
    · intro e; exact (fresh i).2 (e ▸ hit u)
    · exact ((ht _ _).mp (toY (old u).property)).1)
  refine ⟨g,?_⟩
  rintro (u|i|t) (v|j|w) h
  all_goals try exact h.elim
  · exact arc u v h
  · exact toY (old u).property
  · exact toY (fresh i).1

/-- General transfer to Sumner's order for arbitrary old graphs. -/
theorem universal {U : Type} [Fintype U] {D : U → U → Prop} (attach : U → Prop) (b N : ℕ)
    (body : Universal D N) (fits : N ≤ Fintype.card U+b) (positive : 0 < Fintype.card U+b) :
    Universal (Arc D attach b) (2*(Fintype.card U+b)) := by
  intro V _ R ht room
  obtain ⟨y,_,_,dy⟩ := Attachment.degrees_on (rev R) (tournament_reverse ht) univ 0
    (Fintype.card U+b) (by rw [card_univ]; omega)
  apply at_sink D attach b R ht y _ dy
  apply body _ (tournament_pull ht Subtype.val_injective)
  rw [Fintype.card_coe]
  exact fits.trans dy

/-- For an arbitrary outgoing arborescence, at most b+1 terminal vertices
suffice to attach a common sink and b new incoming leaves at Sumner's order. -/
theorem arborescence (A : Plan) (attach : A.Node → Prop) (b : ℕ) (few : A.tips.card≤b+1) :
    Universal (Arc (Greedy.Child A.parent A.root) attach b) (2*(Fintype.card A.Node+b)) := by
  refine universal attach b (Fintype.card A.Node+b) ?_ le_rfl ?_
  · intro V _ R ht room
    obtain ⟨f,rule⟩ := A.embed R ht (by omega)
    exact ⟨f,fun p v c => (rule p).1 v ((A.mem p v).mpr c)⟩
  · have pos := Fintype.card_pos_iff.mpr (show Nonempty A.Node from ⟨A.root⟩)
    omega

end SumnerLocal.ThreeArmBounds.SinkExtension
