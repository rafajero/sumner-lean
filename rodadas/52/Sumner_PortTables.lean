import Sumner_PortOrders
import Sumner_PortGrowth

namespace SumnerLocal.ThreeArmBounds.AdaptiveReserve.PortOrder
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

private theorem split_card {V : Type} [DecidableEq V] (S A B : Finset V)
    (cover : S⊆A∪B) (disj : Disjoint A B) : (S∩A).card+(S∩B).card=S.card := by
  have apart := disj.mono (inter_subset_right S A) (inter_subset_right S B)
  rw [← card_union_of_disjoint apart,← inter_union_distrib_left,inter_eq_left.mpr cover]

/-- Both bipartitions have m vertices on either side. Their four overlap
sizes are t,m-t,m-t,t for some t between zero and m, inclusive. -/
theorem tables {V : Type} [DecidableEq V] (A B C D : Finset V) (m : ℕ)
    (ab : Disjoint A B) (cd : Disjoint C D) (same : A∪B=C∪D)
    (a : A.card=m) (b : B.card=m) (c : C.card=m) :
    ∃ t : Fin (m+1), (A∩C).card=t.val ∧ (A∩D).card=m-t.val ∧
      (B∩C).card=m-t.val ∧ (B∩D).card=t.val := by
  have sa : A⊆C∪D := same ▸ subset_union_left _ _
  have sb : B⊆C∪D := same ▸ subset_union_right _ _
  have sc : C⊆A∪B := same.symm ▸ subset_union_left _ _
  have row := split_card A C D sa cd
  have col := split_card C A B sc ab
  have last := split_card B C D sb cd
  rw [inter_comm C A,inter_comm C B] at col
  exact ⟨⟨(A∩C).card,by omega⟩,rfl,by dsimp; omega,by dsimp; omega,by dsimp; omega⟩

private theorem pool_mem {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (x y z : V) (p : Adjacent.Port) : z∈Adjacent.pool R x y p ↔
    z≠x ∧ z≠y ∧ (if p.2 then R (Adjacent.endpoint x y p.1) z else R z (Adjacent.endpoint x y p.1)) := by
  classical
  rcases p with ⟨(_|_),(_|_)⟩ <;>
    simp only [Adjacent.pool,Adjacent.endpoint,Bool.false_eq_true,Bool.true_eq,if_true,if_false,mem_erase,mem_nb]
  · exact ⟨fun ⟨ny,e⟩ => ⟨((ht _ _).mp e).1,ny,e⟩,fun h => ⟨h.2.1,h.2.2⟩⟩
  · exact ⟨fun ⟨ny,e⟩ => ⟨((ht _ _).mp e).1.symm,ny,e⟩,fun h => ⟨h.2.1,h.2.2⟩⟩
  · exact ⟨fun ⟨nx,e⟩ => ⟨nx,((ht _ _).mp e).1,e⟩,fun h => ⟨h.1,h.2.2⟩⟩
  · exact ⟨fun ⟨nx,e⟩ => ⟨nx,((ht _ _).mp e).1.symm,e⟩,fun h => ⟨h.1,h.2.2⟩⟩

/-- The two endpoint partitions of an actual tournament arc have the
same external ground set; at each endpoint its two pools are disjoint. -/
private theorem partition {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop)
    (ht : Tournament R) (x y : V) (side : Bool) :
    Disjoint (Adjacent.pool R x y (side,false)) (Adjacent.pool R x y (side,true)) ∧
    ∀ z,z∈Adjacent.pool R x y (side,false) ∪ Adjacent.pool R x y (side,true) ↔ z≠x ∧ z≠y := by
  constructor
  · apply disjoint_left.mpr
    intro z i o
    have a := (pool_mem R ht x y z (side,false)).mp i
    have b := (pool_mem R ht x y z (side,true)).mp o
    exact ((ht _ _).mp a.2.2).2 b.2.2
  · intro z
    rw [mem_union,pool_mem R ht,pool_mem R ht]
    constructor
    · rintro (h|h) <;> exact ⟨h.1,h.2.1⟩
    · rintro ⟨nx,ny⟩
      by_cases h : R (Adjacent.endpoint x y side) z
      · exact Or.inr ⟨nx,ny,h⟩
      · have ne : z≠Adjacent.endpoint x y side := by cases side <;> assumption
        exact Or.inl ⟨nx,ny,(ht _ _).mpr ⟨ne,h⟩⟩

/-- Every degree-(15,14) arc has one of the fifteen initial tables. -/
theorem actual_tables {R : Fin 30 → Fin 30 → Prop} (ht : Tournament R)
    {x y : Fin 30} (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    let p := Adjacent.pool R x y
    ∃ t : Fin 15, (p (false,false)∩p (true,false)).card=t.val ∧
      (p (false,false)∩p (true,true)).card=14-t.val ∧
      (p (false,true)∩p (true,false)).card=14-t.val ∧
      (p (false,true)∩p (true,true)).card=t.val := by
  dsimp only
  have L := partition R ht x y false
  have H := partition R ht x y true
  apply tables _ _ _ _ 14 L.1 H.1 (Finset.ext fun z => (L.2 z).trans (H.2 z).symm)
  all_goals rw [pool_card ht xy,dx,dy]


theorem on_balanced_arc {X : Type} {D : X → X → Prop} (A : Rule D) (left right : X)
    (lx : A.anchor left=some false) (ry : A.anchor right=some true) (budget : ∀ p,A.need p≤14)
    (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : X ↪ Fin 30,f left=x ∧ f right=y ∧ ∀ u v,D u v → R (f u) (f v) := by
  obtain ⟨f,arcs,marks⟩ := A.place R ht x y xy (by
    intro p
    rw [pool_card ht xy,dx,dy]
    rcases p with ⟨(_|_),(_|_)⟩ <;> exact budget _)
  exact ⟨f,marks _ _ lx,marks _ _ ry,arcs⟩

theorem balanced {X K : Type} {D : X → X → Prop} (P : K → Pivot.Rule D) (A : Rule D)
    (cover : ∀ z : Fin 30,(14≤z.val ∧ z.val≤15) ∨ ∃ k,
      (P k).outgoing≤z.val ∧ z.val+(P k).incoming<30) (budget : ∀ p,A.need p≤14) :
    Universal D 30 := by
  apply ScoreSeed.by_scores P 30 14 15 cover
  intro R ht scores
  obtain ⟨x,y,xy,hx,hy⟩ := crossing 15 (by decide) R ht
  have sx := scores x
  have sy := scores y
  have total := RootDegrees.degree_total R ht y
  simp only [Fintype.card_fin] at total
  apply A.realize R ht x y xy
  intro p
  rw [pool_card ht xy,show (nb R x).card=15 by omega,show (nb R y).card=14 by omega]
  rcases p with ⟨(_|_),(_|_)⟩ <;> exact budget _

end SumnerLocal.ThreeArmBounds.AdaptiveReserve.PortOrder
