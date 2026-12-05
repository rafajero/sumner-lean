import Sumner_ThreeFork

namespace SumnerLocal.ThreeArmBounds.Pivot.ThreeFork
open MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open ForkExchange

/-- In a directed triangle every possible centre already has one tip. A free
vertex with the requested second edge supplies the other tip. -/
theorem spare {X V : Type} {D : X → X → Prop} {R : V → V → Prop} {p : X} {side s : Bool}
    {l : Fin 3 ↪ X} (h : Leaves D p side l) (law : Tournament R) (f : X ↪ V)
    (fa : ∀ u v,D u v → R (f u) (f v)) (i j : Fin 3) (z : V) (unused : ∀ x,f x≠z)
    (one : orient R s (f (l i)) (f (l j))) (two : orient R s (f (l i)) z) :
    Embeds (Fork D (l 0) (l 1) (l 2) s) R := by
  let g : Fin 3 ↪ V := ⟨[f (l i),f (l j),z].get,List.nodup_iff_injective_get.mp (by
    simp [List.nodup_cons,((orient_law law s _ _).mp one).1,unused])⟩
  have three : ∀ k : Fin 3,k=0 ∨ k=1 ∨ k=2 := by decide
  apply place h 0 1 2 f fa g _ _ one two
  · intro k x away
    rcases three k with rfl|rfl|rfl
    exacts [fun e => away i (f.injective e),fun e => away j (f.injective e),(unused x).symm]
  · intro k h1 h2
    rcases three k with rfl|rfl|rfl
    · have hp := h.present i; cases side <;> exact fa _ _ hp
    · exact (h1 rfl).elim
    · exact (h2 rfl).elim

/-- A five-vertex host with a marked pivot 0, a directed triangle on 1,2,3
and one free vertex 4. This obstructs repairs that keep the pivot fixed. -/
def exampleEdges (s : Bool) : Edges 5 :=
  [(1,0),(2,0),(3,0),(0,4),(1,2),(2,3),(3,1)] ++
    (if s then [(4,1),(4,2),(4,3)] else [(1,4),(2,4),(3,4)])

theorem fixed_pivot_obstruction : ∀ s : Bool,
    Tournament (edge (exampleEdges s)) ∧
    edge (exampleEdges s) 1 0 ∧ edge (exampleEdges s) 2 0 ∧ edge (exampleEdges s) 3 0 ∧
    ¬∃ c u v : Fin 5,edge (exampleEdges s) c 0 ∧ u≠0 ∧ v≠0 ∧ u≠v ∧
        orient (edge (exampleEdges s)) s c u ∧ orient (edge (exampleEdges s)) s c v := by
  unfold Tournament orient
  decide

end SumnerLocal.ThreeArmBounds.Pivot.ThreeFork
