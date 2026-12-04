import Sumner_SeededCore
import Sumner_PortTables

namespace SumnerLocal.ThreeArmBounds.AdaptiveReserve.PortOrder
open Finset MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

/-- Start the ordinary greedy core embedding with a preassigned directed
edge. All final images of the two original vertices are prescribed. -/
theorem rooted_core {C V : Type} [Fintype C] [Fintype V] {E : C → C → Prop}
    (T : Rooting E) (right : C) (ne : right≠T.root) (parent : T.parent right=T.root)
    (arc : E T.root right) (R : V → V → Prop) (ht : Tournament R) (x y : V)
    (xy : R x y) (deg : Deferred.Semidegree R (Fintype.card C-1)) :
    ∃ f : C ↪ V,f T.root=x ∧ f right=y ∧ ∀ u v,E u v → R (f u) (f v) := by
  classical
  let K : Finset C := {T.root,right}
  let z (v : C) := if v=T.root then x else y
  have kind (i : C) (hi : i∈K) : i=T.root ∨ i=right := by simpa [K] using hi
  have rx : T.root∈K := by simp [K]
  have ry : right∈K := by simp [K]
  have closed (i : C) (hi : i∈K) : T.parent i∈K := by
    rcases kind i hi with rfl|rfl
    · rw [T.fixed]; exact rx
    · rw [parent]; exact rx
  have inject : Set.InjOn z (↑K) := by
    intro i hi j hj equal
    rcases kind i hi with a|a <;> rcases kind j hj with d|d
    · exact a.trans d.symm
    · exact False.elim (((ht _ _).mp xy).1 (by simpa [z,a,d,ne] using equal))
    · exact False.elim (((ht _ _).mp xy).1.symm (by simpa [z,a,d,ne] using equal))
    · exact a.trans d.symm
  have out : T.signed.up right=true := by
    change decide (E (T.parent right) right)=true
    exact decide_eq_true (parent.symm ▸ arc)
  obtain ⟨f,agree,edges⟩ := TwoParents.grow_from T.signed R ht K rx closed z inject (by
    intro i hi ir
    rw [(kind i hi).resolve_left ir]
    change orient R (T.signed.up right) (z (T.parent right)) (z right)
    simpa [out,parent,z,ne,orient] using xy) deg
  exact ⟨f,by simpa [z] using agree _ rx,by simpa [z,ne] using agree _ ry,
    fun u v h => edges u v ((T.arcs_iff _ _).mpr h)⟩

/-- Leave one same-direction leaf at each of two distinct parents. After
their core is embedded, the edge between the parents saves one place in
at least one of their two neighborhoods. -/
theorem two_leaf_space {C V : Type} [Fintype C] [Fintype V] (R : V → V → Prop)
    (ht : Tournament R) (f : C ↪ V) (p q : C) (ne : p≠q) (b : Bool)
    (deg : Deferred.Semidegree R (Fintype.card C)) :
    1≤(TwoParents.freePool R f p b).card ∧ 1≤(TwoParents.freePool R f q b).card ∧
      2≤(TwoParents.freePool R f p b ∪ TwoParents.freePool R f q b).card := by
  classical
  let D := orient R b
  have hd : Tournament D := orient_law ht b
  have large (v) : Fintype.card C≤(nb D v).card := by
    cases b
    · exact (deg v).1
    · exact (deg v).2
  have m : 2≤Fintype.card C := by
    have h := card_le_univ ({p,q} : Finset C)
    simpa [card_pair ne] using h
  let A := (nb D (f p)).erase (f q)
  let B := (nb D (f q)).erase (f p)
  have la := (pred_card_le_card_erase (s:=nb D (f p)) (a:=f q))
  have lb := (pred_card_le_card_erase (s:=nb D (f q)) (a:=f p))
  have lp := large (f p)
  have lq := large (f q)
  have enough : Fintype.card C≤(A∪B).card := by
    by_cases h : D (f p) (f q)
    · have eq : B=nb D (f q) := erase_eq_of_not_mem (fun v => ((hd _ _).mp h).2 ((mem_nb _ _ _).mp v))
      exact (lq.trans_eq (congrArg Finset.card eq.symm)).trans (card_le_card (subset_union_right _ _))
    · have eq : A=nb D (f p) := erase_eq_of_not_mem (fun v => h ((mem_nb _ _ _).mp v))
      exact (lp.trans_eq (congrArg Finset.card eq.symm)).trans (card_le_card (subset_union_left _ _))
  apply TwoParents.reserve R ht f p q ne b b 1 1 A B
  · intro v h; exact ⟨(mem_erase.mp h).1,(mem_nb _ _ _).mp (mem_erase.mp h).2⟩
  · intro v h; exact ⟨(mem_erase.mp h).1,(mem_nb _ _ _).mp (mem_erase.mp h).2⟩
  · dsimp [A]; omega
  · dsimp [B]; omega
  · omega

theorem labelled_leaves {X C V : Type} [Fintype C] [Fintype V] (D : X → X → Prop)
    (E : C → C → Prop) (T : Rooting E) (r p q : C) (b : Bool) (right : r≠T.root)
    (par : T.parent r=T.root) (coreEdge : E T.root r) (diff : p≠q)
    (label : X ↪ TwoParents.Nodes C 1 1) (arcs : ∀ u v,D u v → TwoParents.Arc E p q b b (label u) (label v))
    (s t : X) (ls : label s=.inl T.root) (rt : label t=.inl r)
    (R : V → V → Prop) (ht : Tournament R) (x y : V) (xy : R x y)
    (deg : Deferred.Semidegree R (Fintype.card C)) :
    ∃ g : X ↪ V,g s=x ∧ g t=y ∧ ∀ u v,D u v → R (g u) (g v) := by
  obtain ⟨f,fx,fy,h⟩ := rooted_core T r right par coreEdge R ht x y xy (by
    intro v; obtain ⟨i,o⟩ := deg v; constructor <;> omega)
  obtain ⟨one,two,both⟩ := two_leaf_space R ht f p q diff b deg
  obtain ⟨g,keep,body⟩ := TwoParents.extend R f h p q b b 1 1 one two both
  refine ⟨label.trans g,?_,?_,fun u v e => body _ _ (arcs u v e)⟩
  · change g (label s)=x; rw [ls,keep,fx]
  · change g (label t)=y; rw [rt,keep,fy]

end SumnerLocal.ThreeArmBounds.AdaptiveReserve.PortOrder
