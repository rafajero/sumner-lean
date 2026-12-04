import Sumner_AdjacentHall
import Sumner_ResidualPieces

namespace SumnerLocal.ThreeArmBounds.Adjacent.First
open Finset MixedBrooms SinkExtension Pivot Pivot.FirstResidual
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped BigOperators Classical

/-- Slots at (left-in, left-out, right-in, right-out), in the original labelling. -/
abbrev four {α : Type} (a b c d : α) : Port → α
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

abbrev size := four 4 3 0 3
abbrev budget := four 4 4 0 3
def graphs (p : Port) : Edges (size p) :=
  match p with
  | (false,false) => g1
  | (false,true) => g6
  | (true,false) => g4
  | (true,true) => g5

private theorem forests (p : Port) : Universal (edge (graphs p)) (budget p) := by
  rcases p with ⟨(_|_),(_|_)⟩
  · exact @piece1
  · exact @piece6
  · exact @piece4
  · exact @piece5

def roles : Fin 12 → Nodes (fun p => Fin (size p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 3)⟩,
    .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩,
    .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,true),(0 : Fin 3)⟩, .inr ⟨(true,true),(1 : Fin 3)⟩,
    .inr ⟨(true,true),(2 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩] :
    List (Nodes (fun p => Fin (size p)))).get

/-- The same host arc simultaneously realizes the two prescribed tree vertices. -/
theorem on_marked_arc {V : Type} [Fintype V] {R : V → V → Prop} (ht : Tournament R)
    (x y : V) (xy : R x y) (hi : 12 ≤ (nb (rev R) x).card)
    (hx : 7 ≤ (nb R x).card) (hy : 7 ≤ (nb R y).card) :
    ∃ f : Fin 12 ↪ V, f 0=x ∧ f 1=y ∧ ∀ u v, edge g0 u v → R (f u) (f v) := by
  classical
  apply labelled (edge g0) (fun p => edge (graphs p)) budget forests
    ⟨roles,by intro u v; exact (by decide : ∀ a b, roles a=roles b → a=b) u v⟩
    (by decide) 0 1 rfl rfl R ht x y xy
  apply hall_of_limits _ budget (four 11 6 0 7) (by decide)
  rintro ⟨(_|_),(_|_)⟩
  · have h := pred_card_le_card_erase (s := nb (rev R) x) (a := y)
    change 11 ≤ ((nb (rev R) x).erase y).card
    omega
  · have h := pred_card_le_card_erase (s := nb R x) (a := y)
    change 6 ≤ ((nb R x).erase y).card
    omega
  · exact Nat.zero_le _
  · have absent : x∉nb R y := fun h => ((ht _ _).mp xy).2 ((mem_nb R _ _).mp h)
    change 7 ≤ ((nb R y).erase x).card
    rwa [erase_eq_of_not_mem absent]

/-- Unconditional Sumner bound for the first residual of the two old tests. -/
theorem first_residual : Universal (edge g0) 22 := by
  apply of_exact
  intro R ht
  classical
  let d := fun v => (nb R v).card
  have total (v) : d v + (nb (rev R) v).card=21 := by
    have h := RootDegrees.degree_total R ht v
    rw [Fintype.card_fin] at h
    dsimp [d]; omega
  by_cases low : ∃ v, d v ≤ 6
  · obtain ⟨v,small⟩ := low
    have dv := total v
    by_cases tiny : d v≤2
    · exact rule0at10.realize R ht v (show 19≤_ by omega) (Nat.zero_le _)
    · exact rule0at1.realize R ht v (show 15≤_ by omega) (show 3≤d v by omega)
  have lower (v) : 7≤d v := by have h : ¬d v≤6 := fun e => low ⟨v,e⟩; omega
  obtain ⟨x,_,hi,hx⟩ := Attachment.degrees_on R ht univ 4 7 (by decide)
  change 4≤(nb (rev R) x).card at hi
  change 7≤d x at hx
  by_cases enough : 8≤d x
  · exact rule0at0.realize R ht x hi enough
  have dx := total x
  obtain ⟨y,ym⟩ := card_pos.mp (show 0<(nb R x).card from (by change 0<d x; omega))
  obtain ⟨f,_,_,edges⟩ := on_marked_arc ht x y ((mem_nb R _ _).mp ym)
    (by omega) hx (lower y)
  exact ⟨f,edges⟩

/-- The second census residual with its actual labels, globally reversed. -/
def dualTree : Edges 12 := [(1,0),(2,0),(0,3),(0,4),(0,5),(0,6),
  (7,1),(8,1),(9,1),(10,2),(11,2)]

theorem second_residual : Universal (edge dualTree) 22 := by
  intro V _ R ht room
  obtain ⟨f,arcs⟩ := first_residual (rev R) (tournament_reverse ht) room
  have reverse : ∀ u v, edge dualTree u v → edge g0 v u := by decide
  exact ⟨f,fun u v h => arcs v u (reverse u v h)⟩

end SumnerLocal.ThreeArmBounds.Adjacent.First
