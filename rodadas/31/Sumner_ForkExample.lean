import Sumner_ForkDegrees

namespace SumnerLocal.ThreeArmBounds.ForkExample
open MixedBrooms

/-- Two binary branchings in one backward component, 4→3, 5→3, 6→4, 7→4.
    The complete edge list fixes the labelled tree. -/
def arcs : List (Fin 13 × Fin 13) := [
  (0,1),(2,1),(1,3),(4,3),(5,3),(6,4),(7,4),
  (2,8),(2,9),(2,10),(3,11),(4,12)]

def Adj (u v : Fin 13) : Prop := (u,v) ∈ arcs
instance : DecidableRel Adj := fun u v => inferInstanceAs (Decidable ((u,v) ∈ arcs))

def parent (v : Fin 13) : Fin 13 :=
  match v.val with
  | 0 | 1 => 0
  | 2 | 3 => 1
  | 4 | 5 => 3
  | 6 | 7 | 12 => 4
  | 8 | 9 | 10 => 2
  | _ => 3

noncomputable def rooted : Rooting Adj where
  root := 0
  parent := parent
  rank := Fin.val
  fixed := rfl
  before := by decide
  underlying := by decide
  asymmetric := by decide

theorem input_counts : rooted.extraByDegrees = 2 ∧ rooted.forwardParents = 5 := by decide

theorem in_twenty_four {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (room : 24 ≤ Fintype.card V) : ∃ f : Fin 13 ↪ V, ∀ u v, Adj u v → R (f u) (f v) := by
  exact rooted.at_sumner_by_degrees (by decide) (by decide)
    (by rw [input_counts.1,input_counts.2]) R ht (by simpa using room)

end SumnerLocal.ThreeArmBounds.ForkExample
