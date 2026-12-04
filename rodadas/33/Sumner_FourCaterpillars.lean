import Sumner_SinkExtension
import Sumner_UnequalLabels

namespace SumnerLocal.ThreeArmBounds.FourCaterpillars
open Finset MixedBrooms SinkExtension

/-- The six-vertex body has four successors of 0. A fifth edge at 2 can
point in either direction. Its old vertex 1 is the attachment point. -/
def Core (outward : Bool) (u v : Fin 6) : Prop :=
  (u=0 ∧ (v=1 ∨ v=2 ∨ v=3 ∨ v=4)) ∨
    if outward then u=2 ∧ v=5 else u=5 ∧ v=2

instance (d : Bool) : DecidableRel (Core d) := fun _ _ => by unfold Core; infer_instance

private noncomputable def oldRole (u : Fin 6) : DoubleStar.Unequal.Vertex 3 1 :=
  match u.val with
  | 0 => .inl (.inl ())
  | 1 => .inl (.inr 0)
  | 2 => .inr (.inl ())
  | 3 => .inl (.inr 1)
  | 4 => .inl (.inr 2)
  | _ => .inr (.inr 0)

private noncomputable instance : DecidableRel (DoubleStar.Unequal.Arc 3 1) :=
  fun _ _ => by unfold DoubleStar.Unequal.Arc; infer_instance

theorem inward_in_eight : Universal (Core false) 8 := by
  intro V _ R ht room
  obtain ⟨f,arcs⟩ := DoubleStar.Unequal.at_two_less R ht 3 1 (by decide) (by decide)
    (by rw [DoubleStar.Unequal.order]; omega)
  have inj : ∀ i j : Fin 6, oldRole i=oldRole j → i=j := by decide
  have edges : ∀ u v, Core false u v ↔ DoubleStar.Unequal.Arc 3 1 (oldRole u) (oldRole v) := by decide
  exact ⟨(⟨oldRole,inj⟩ : Fin 6 ↪ _).trans f,fun u v uv => arcs _ _ ((edges u v).mp uv)⟩

private def par (v : Fin 6) : Fin 6 := if v=5 then 2 else 0
private def children (v : Fin 6) : List (Fin 6) := if v=0 then [1,2,3,4] else if v=2 then [5] else []

private noncomputable def body : Plan where
  Node := Fin 6
  finite := inferInstance
  root := 0
  parent := par
  root_parent := by decide
  serial := ⟨Fin.val,Fin.val_injective⟩
  first := rfl
  prior := by decide
  kids := children
  nodup := by decide
  mem := by unfold Greedy.Child; decide

theorem outward_in_nine : Universal (Core true) 9 := by
  let leaves : Finset (Fin 6) := {1,3,4,5}
  have leafTest : ∀ v : Fin 6, children v=[] ↔ v ∈ leaves := by decide
  have tips : body.tips=leaves := by
    ext v
    exact (body.mem_tips v).trans (leafTest v)
  have count : leaves.card=4 := by decide
  have edge : ∀ u v : Fin 6, Core true u v ↔ v ∈ children u := by decide
  intro V _ R ht room
  obtain ⟨f,rule⟩ := body.embed R ht (by rw [tips,count]; change 6+4 ≤ Fintype.card V+1; omega)
  exact ⟨f,fun u v uv => (rule u).1 v ((edge u v).mp uv)⟩

abbrev Pattern (d : Bool) := SinkExtension.Arc (Core d) (fun v => v=(1:Fin 6)) 3

theorem pattern_eighteen (d : Bool) : Universal (Pattern d) 18 := by
  have nine : Universal (Core d) 9 := by
    cases d with
    | false => intro V _ R ht n; exact inward_in_eight R ht (by omega)
    | true => exact outward_in_nine
  intro V _ R ht room
  apply SinkExtension.universal (D := Core d) (fun v : Fin 6 => v=1) 3 9 (by exact @nine)
    (by decide) (by decide) R ht
  simpa only [Fintype.card_fin] using room

/-- Exact labelled edge lists from round 32's remaining.csv, in its row order. -/
def edgeList (k : Fin 4) : List (Fin 10 × Fin 10) :=
  ([(0,1),(0,2),(0,3),(0,4),(1,5)] : List (Fin 10 × Fin 10)) ++ (match k.val with
  | 0 => [(6,2),(7,5),(8,5),(9,5)]
  | 1 => [(2,6),(7,5),(8,5),(9,5)]
  | 2 => [(6,5),(7,5),(8,5),(9,6)]
  | _ => [(6,5),(7,5),(8,5),(6,9)] : List (Fin 10 × Fin 10))

def Ten (k : Fin 4) (u v : Fin 10) := (u,v) ∈ edgeList k
instance (k : Fin 4) : DecidableRel (Ten k) := fun _ _ => by unfold Ten; infer_instance

private abbrev Roles := SinkExtension.Vertex (Fin 6) 3

private noncomputable def forwardRole (u : Fin 10) : Roles :=
  match u.val with
  | 0 => .inl 0
  | 1 => .inl 1
  | 2 => .inl 2
  | 3 => .inl 3
  | 4 => .inl 4
  | 5 => .inr (.inr ())
  | 6 => .inl 5
  | 7 => .inr (.inl 0)
  | 8 => .inr (.inl 1)
  | _ => .inr (.inl 2)

private noncomputable def reversedRole (u : Fin 10) : Roles :=
  match u.val with
  | 0 => .inr (.inr ())
  | 1 => .inl 1
  | 2 => .inr (.inl 0)
  | 3 => .inr (.inl 1)
  | 4 => .inr (.inl 2)
  | 5 => .inl 0
  | 6 => .inl 2
  | 7 => .inl 3
  | 8 => .inl 4
  | _ => .inl 5

private noncomputable def role (k : Fin 4) (u : Fin 10) : Roles :=
  if 2≤k.val then reversedRole u else forwardRole u

private def direction (k : Fin 4) := k.val==1 || k.val==2

private noncomputable instance (d : Bool) : DecidableRel (Pattern d) := by
  rintro (u|i|s) (v|j|t) <;> unfold Pattern SinkExtension.Arc <;> infer_instance

private theorem original_edges : ∀ (k : Fin 4) (u v : Fin 10), Ten k u v ↔
    if 2≤k.val then Pattern (direction k) (role k v) (role k u)
    else Pattern (direction k) (role k u) (role k v) := by decide

/-- All four trees embed, on their original labels, in every tournament on
at least 18 vertices. The equivalence above checks every possible arc. -/
theorem all_four (k : Fin 4) : Universal (Ten k) 18 := by
  have injective : ∀ (j : Fin 4) (u v : Fin 10), role j u=role j v → u=v := by decide
  let e : Fin 10 ↪ Roles := ⟨role k,injective k⟩
  intro V _ R ht room
  by_cases rev : 2≤k.val
  · obtain ⟨f,arcs⟩ := pattern_eighteen (direction k) (fun u v => R v u) (tournament_reverse ht) room
    refine ⟨e.trans f,fun u v uv => arcs (role k v) (role k u) ?_⟩
    simpa only [if_pos rev] using (original_edges k u v).mp uv
  · obtain ⟨f,arcs⟩ := pattern_eighteen (direction k) R ht room
    refine ⟨e.trans f,fun u v uv => arcs (role k u) (role k v) ?_⟩
    simpa only [if_neg rev] using (original_edges k u v).mp uv

end SumnerLocal.ThreeArmBounds.FourCaterpillars
