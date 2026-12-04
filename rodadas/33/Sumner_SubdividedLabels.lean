import Sumner_SubdividedStar
import Sumner_SinkExtension
import Sumner_FanSharp

namespace SumnerLocal.ThreeArmBounds.SubdividedStar
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels
open scoped Classical

abbrev Nodes (a b : ℕ) := (Unit ⊕ Fin a) ⊕ (Unit ⊕ (Unit ⊕ Fin b))
def Arc (a b : ℕ) : Nodes a b → Nodes a b → Prop
  | .inl (.inl _), .inl (.inr _) => True
  | .inl (.inl _), .inr (.inl _) => True
  | .inr (.inl _), .inr (.inr (.inl _)) => True
  | .inr (.inr (.inr _)), .inr (.inr (.inl _)) => True
  | _, _ => False

instance (a b : ℕ) : DecidableRel (Arc a b) := by
  rintro ((u|i)|m|v|j) ((u'|i')|m'|v'|j') <;> unfold Arc <;> infer_instance

theorem order (a b : ℕ) : Fintype.card (Nodes a b)=a+b+3 := by simp [Nodes]; omega

theorem labelled {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) {a b : ℕ}
    (copy : Present R a b) : Embeds (Arc a b) R := by
  obtain ⟨x,z,y,xy,xz,zy,L,I,cl,ci,dis,hl,hi⟩ := copy
  let l := labels L cl
  let i := labels I ci
  have left (j : Fin a) := hl _ (labels_mem L cl j)
  have right (j : Fin b) := hi _ (labels_mem I ci j)
  let X := combine (point x) l (fun _ j => ((ht _ _).mp (left j).1).1)
  let Y := combine (point y) i (fun _ j => ((ht _ _).mp (right j).1).1.symm)
  let Z := combine (point z) Y (by
    rintro _ (_|j)
    · exact ((ht _ _).mp zy).1
    · exact (right j).2.1.symm)
  let f := combine X Z (by
    rintro (_|j) (_|_|t)
    · exact ((ht _ _).mp xz).1
    · exact xy
    · exact (right t).2.2.symm
    · exact (left j).2.1
    · exact (left j).2.2
    · intro eq; exact disjoint_left.mp dis (labels_mem L cl j) (eq ▸ labels_mem I ci t))
  refine ⟨f,?_⟩
  rintro ((_|j)|_|_|k) ((_|j')|_|_|k') h
  all_goals try exact h.elim
  · exact (left j').1
  · exact xz
  · exact zy
  · exact (right k).1

theorem at_two_less (a b : ℕ) (pos : 0<a+b) :
    Universal (Arc a b) (2*Fintype.card (Nodes a b)-4) := by
  intro V _ R ht room
  rw [order] at room
  exact labelled R ht (two_saved R ht a b pos (by omega))

private theorem fan {V : Type} [Fintype V] {R : V → V → Prop} (ht : Tournament R) {a b}
    (copy : Embeds (Arc a b) R) : Attachment.PathFan.Fan R univ 0 (a+1) := by
  classical
  obtain ⟨f,edges⟩ := copy
  let x : Nodes a b := .inl (.inl ())
  let z : Nodes a b := .inr (.inl ())
  let lab : Fin a ↪ V := ⟨fun j => f (.inl (.inr j)),
    fun _ _ eq => Sum.inr.inj (Sum.inl.inj (f.injective eq))⟩
  let L := univ.map lab
  have fresh : f z ∉ L := by
    intro m; obtain ⟨j,_,eq⟩ := mem_map.mp m
    exact Sum.noConfusion (f.injective eq)
  refine ⟨f x,[],insert (f z) L,rfl,by simp,List.Chain.nil,by simp,by simp [fresh,L],?_⟩
  intro w m
  have arc : R (f x) w := by
    rcases mem_insert.mp m with rfl|m
    · exact edges x z trivial
    · obtain ⟨j,_,rfl⟩ := mem_map.mp m
      exact edges x (.inl (.inr j)) trivial
  exact ⟨mem_univ _,by simpa using ((ht _ _).mp arc).1.symm,arc⟩

/-- Sharp as a uniform bound at each n≥4, allowing one side to be empty.
The lower bound is witnessed by a regular tournament. -/
theorem uniform_exact (n N : ℕ) (size : 4≤n) :
    (∀ a b, a+b+3=n → Universal (Arc a b) N) ↔ 2*n-4 ≤ N := by
  constructor
  · intro all
    let a := n-3
    have forced : Attachment.PathFan.ForcesFan 0 (a+1) N := by
      intro V _ R ht room
      exact fan ht (all a 0 (by dsimp [a]; omega) R ht room)
    have bound := (Attachment.PathFan.exact_fan_order 0 (a+1) N (by omega)).mp forced
    dsimp [a] at bound; omega
  · intro limit a b h V _ R ht room
    exact at_two_less a b (by omega) R ht (by rw [order]; omega)

/-- These are the six arrows of the subdivided-center census representative. -/
def Seven (u v : Fin 7) : Prop :=
  (u=0 ∧ (v=1 ∨ v=2 ∨ v=3)) ∨ (u=1 ∧ v=4) ∨ ((u=5 ∨ u=6) ∧ v=4)

instance : DecidableRel Seven := fun _ _ => by unfold Seven; infer_instance

private noncomputable def sevenRole (u : Fin 7) : Nodes 2 2 :=
  match u.val with
  | 0 => .inl (.inl ())
  | 1 => .inr (.inl ())
  | 2 => .inl (.inr 0)
  | 3 => .inl (.inr 1)
  | 4 => .inr (.inr (.inl ()))
  | 5 => .inr (.inr (.inr 0))
  | _ => .inr (.inr (.inr 1))

theorem seven_in_ten : Universal Seven 10 := by
  intro V _ R ht room
  obtain ⟨f,edges⟩ := at_two_less 2 2 (by decide) R ht (by rw [order]; omega)
  have inj : ∀ i j : Fin 7, sevenRole i=sevenRole j → i=j := by decide
  have sameArcs : ∀ i j, Seven i j ↔ Arc 2 2 (sevenRole i) (sevenRole j) := by decide
  exact ⟨(⟨sevenRole,inj⟩ : Fin 7 ↪ Nodes 2 2).trans f,fun i j h => edges _ _ ((sameArcs i j).mp h)⟩

end SumnerLocal.ThreeArmBounds.SubdividedStar
