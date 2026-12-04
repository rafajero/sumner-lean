import Sumner_StarFamilies
import Sumner_DeferredTwelve

namespace SumnerLocal.ThreeArmBounds.LeafStep
open Finset MixedBrooms SinkExtension Attachment.Graft
open scoped Classical

/-- An arbitrary labelled parent and an independently prescribed direction. -/
def Child {X : Type} (D : X → X → Prop) (p : X) (b : Bool) : Option X → Option X → Prop
  | some i, some j => D i j
  | some i, none => i=p ∧ b=true
  | none, some j => j=p ∧ b=false
  | none, none => False

/-- A successful extension gives a copy of the old labelled tree and a
specific unused neighbor of the prescribed parent. -/
theorem free_neighbor {X V : Type} {D : X → X → Prop} {p : X} {b : Bool} {R : V → V → Prop}
    (extension : Embeds (Child D p b) R) :
    ∃ f : X ↪ V, (∀ i j,D i j → R (f i) (f j)) ∧
      ∃ z, (∀ i,z≠f i) ∧ orient R b (f p) z := by
  obtain ⟨g,edges⟩ := extension
  let f : X ↪ V := ⟨fun i => g (some i),fun _ _ h => Option.some.inj (g.injective h)⟩
  refine ⟨f,fun i j h => edges (some i) (some j) h,g none,?_,?_⟩
  · intro i h; exact Option.noConfusion (g.injective h)
  · cases b
    · exact edges none (some p) ⟨rfl,rfl⟩
    · exact edges (some p) none ⟨rfl,rfl⟩

/-- A reusable sufficient criterion at order n. In the semidegree case L
is deferred at one parent. Outside that case one of the two pivot rules
applies. Each pure pivot budget may reach n + |L| - 1. -/
theorem with_reserve {n : ℕ} (hn : 2≤n) {D : Fin n → Fin n → Prop}
    (t : Rooting D) (L : Finset (Fin n)) (b : Bool) (nr : t.root∉L)
    (parents : ∀ i∈L,t.parent i=t.root) (dirs : ∀ i∈L,orient D b t.root i)
    (closed : ∀ i∉L,t.parent i∉L) (sink source : Pivot.Rule D)
    (si : sink.incoming≤n+L.card-1) (so : sink.outgoing=0)
    (ti : source.incoming=0) (tout : source.outgoing≤n+L.card-1) :
    Universal D (2*n-2) := by
  classical
  have keep : L⊆univ.erase t.root := fun i hi => mem_erase.mpr ⟨fun e => nr (e ▸ hi),mem_univ _⟩
  have less := card_le_card keep
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at less
  apply Deferred.extremes (2*n-2) (n-L.card-1) sink source (by omega) so ti (by omega)
  intro R ht deg
  apply Deferred.leaves t L b nr parents dirs closed (by simpa using hn) R ht (by simp)
  simpa only [Fintype.card_fin] using deg

theorem labelled {n m : ℕ} (B : Pivot.Edges n) (p : Fin n) (b : Bool)
    (G : Pivot.Edges (n+1)) (map : Option (Fin n) → Fin (n+1))
    (inj : Function.Injective map)
    (old : ∀ e∈B,Pivot.edge G (map (some e.1)) (map (some e.2)))
    (leaf : orient (Pivot.edge G) b (map (some p)) (map none))
    (cert : Universal (Pivot.edge G) m) : Universal (Child (Pivot.edge B) p b) m := by
  intro V _ R ht size
  obtain ⟨f,edge⟩ := cert R ht size
  refine ⟨(⟨map,inj⟩ : Option (Fin n) ↪ Fin (n+1)).trans f,?_⟩
  rintro (_|i) (_|j) h
  · exact h.elim
  · obtain ⟨rfl,hb⟩ := h; cases hb; exact edge _ _ leaf
  · obtain ⟨rfl,hb⟩ := h; cases hb; exact edge _ _ leaf
  · exact edge _ _ (old (i,j) h)

/-- Arbitrarily many further leaves into a common sink. They become
isolated vertices of the earlier forest when the sink is removed. -/
theorem repeat_at_sink {U : Type} [Fintype U] (D : U → U → Prop) (marks : U → Prop)
    (k : ℕ) (b : Bool) (j : Option (Fin k)) (budget : Universal D (Fintype.card U+1))
    (k2 : 2≤k) (fits : k≤Fintype.card U+2) (r : ℕ) :
    Universal (StarPacking.Tree (ForestBudget.Split D (fun _ _ : Fin r => False))
      (Sum.elim marks (fun _ => True)) k b j) (2*(Fintype.card U+r+k+1)) := by
  have isolated : Universal (fun _ _ : Fin r => False) r := by
    intro V _ R _ room
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin r)≤Fintype.card V by simpa)
    exact ⟨f,fun _ _ h => h.elim⟩
  have larger : Universal (ForestBudget.Split D (fun _ _ : Fin r => False)) (Fintype.card (U ⊕ Fin r)+1) := by
    intro V _ R ht room
    apply ForestBudget.pack (D:=D) (E:=fun _ _ : Fin r => False) (a:=Fintype.card U+1) (b:=r)
      (by exact @budget) (by exact @isolated) R ht
    simp only [Fintype.card_sum,Fintype.card_fin] at room; omega
  intro V _ R ht room
  have enough : k≤Fintype.card (U ⊕ Fin r)+2 := by
    simp only [Fintype.card_sum,Fintype.card_fin]; omega
  exact StarPacking.marked_star_sink _ _ _ _ _ (by exact @larger) k2 enough R ht
    (by simpa only [Fintype.card_sum,Fintype.card_fin] using room)

end SumnerLocal.ThreeArmBounds.LeafStep
