import Sumner_CrossingPivots

namespace SumnerLocal.ThreeArmBounds.AdaptiveReserve.PortOrder
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

/-- Each previous branch occupies exactly its order. A zero-cost branch may
use an empty reservation even when previous branches have large images. -/
def Fits {I : Type} (size cost room : I → ℕ) (spent : ℕ) : List I → Prop
  | [] => True
  | i::rest => (cost i=0 ∨ spent+cost i≤room i) ∧ Fits size cost room (spent+size i) rest

instance {I : Type} (size cost room : I → ℕ) (spent : ℕ) (order : List I) :
    Decidable (Fits size cost room spent order) := by
  induction order generalizing spent with
  | nil => exact isTrue True.intro
  | cons i tail ih => unfold Fits; letI := ih (spent+size i); infer_instance

theorem policy {I V : Type} [DecidableEq I] [DecidableEq V] (size cost room : I → ℕ)
    (pool : I → Finset V) (caps : ∀ i,room i≤(pool i).card)
    (order : List I) (unique : order.Nodup) (spent : ℕ) (busy : Finset V)
    (occupied : busy.card≤spent) (enough : Fits size cost room spent order) :
    Policy size cost pool order.length order.toFinset busy := by
  induction order generalizing spent busy with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    obtain ⟨now,later⟩ := enough
    refine ⟨i,by simp,pool i \ busy,Subset.rfl,?_,?_⟩
    · rcases now with zero|space
      · rw [zero]; exact Nat.zero_le _
      · have lower := le_card_sdiff busy (pool i)
        have cap := caps i
        omega
    · intro T _ used
      have erased : (i::tail).toFinset.erase i=tail.toFinset := by
        simp [List.toFinset_cons,Finset.erase_insert,fresh]
      rw [erased]
      apply ih nd (spent+size i) (busy∪T) _ later
      exact (card_union_le _ _).trans (Nat.add_le_add occupied used.le)

abbrev four {α : Type} (a b c d : α) : Adjacent.Port → α
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

/-- A sufficient collection of external neighborhood sizes at a fixed host arc. -/
structure Rule {X : Type} (D : X → X → Prop) where
  need : Adjacent.Port → ℕ
  anchor : X → Option Bool
  place : ∀ {V : Type} [Fintype V] (R : V → V → Prop), Tournament R → ∀ x y,R x y →
    (∀ p,need p≤(Adjacent.pool R x y p).card) → ∃ f : X ↪ V,
      (∀ u v,D u v → R (f u) (f v)) ∧ (∀ i j,anchor i=some j → f i=Adjacent.endpoint x y j)

theorem Rule.realize {X V : Type} [Fintype V] {D : X → X → Prop} (a : Rule D)
    (R : V → V → Prop) (ht : Tournament R) (x y : V) (xy : R x y)
    (cap : ∀ p,a.need p≤(Adjacent.pool R x y p).card) : Embeds D R := by
  obtain ⟨f,edges,_⟩ := a.place R ht x y xy cap
  exact ⟨f,edges⟩

abbrev Forests (a b c d : ℕ) := (p : Adjacent.Port) → Pivot.Edges (four a b c d p)
def forests {a b c d} (A : Pivot.Edges a) (B : Pivot.Edges b)
    (C : Pivot.Edges c) (D : Pivot.Edges d) : Forests a b c d
  | (false,false) => A
  | (false,true) => B
  | (true,false) => C
  | (true,true) => D

theorem four_bounds {a b c d A B C D} (P : Pivot.Edges a) (Q : Pivot.Edges b)
    (S : Pivot.Edges c) (T : Pivot.Edges d) (pa : Universal (Pivot.edge P) A)
    (qb : Universal (Pivot.edge Q) B) (sc : Universal (Pivot.edge S) C) (td : Universal (Pivot.edge T) D)
    (i : Adjacent.Port) : Universal (Pivot.edge (forests P Q S T i)) (four A B C D i) := by
  rcases i with ⟨(_|_),(_|_)⟩
  · exact @pa
  · exact @qb
  · exact @sc
  · exact @td

instance {I : Type} [DecidableEq I] {X : I → Type} (port : I → Adjacent.Port)
    (D : ∀ i,X i → X i → Prop) [∀ i,DecidableRel (D i)] :
    DecidableRel (AdaptiveReserve.Arc port D) := by
  rintro (i|⟨p,u⟩) (j|⟨q,v⟩) <;> unfold AdaptiveReserve.Arc <;> infer_instance

/-- Check an explicit labelled decomposition: only the original edges need
to be present in the larger relation used for the four branch forests. -/
noncomputable def labelled {n : ℕ} (G : Pivot.Edges n) (size cost room : Adjacent.Port → ℕ)
    (F : ∀ p,Pivot.Edges (size p)) (bounds : ∀ p,Universal (Pivot.edge (F p)) (cost p))
    (roles : Fin n → Nodes (fun p => Fin (size p))) (inj : Function.Injective roles)
    (arcs : ∀ e∈G,AdaptiveReserve.Arc id (fun i => Pivot.edge (F i)) (roles e.1) (roles e.2))
    (order : List Adjacent.Port) (nd : order.Nodup) (all : order.toFinset=univ)
    (len : order.length=Fintype.card Adjacent.Port) (fit : Fits size cost room 0 order) :
    Rule (Pivot.edge G) where
  need := room
  anchor := fun i => (roles i).elim some (fun _ => none)
  place := by
    intro V _ R ht x y xy cap
    classical
    have plan := policy size cost room (Adjacent.pool R x y) cap order nd 0 ∅ (by simp) fit
    rw [all,len] at plan
    obtain ⟨f,fx,fy,arrow⟩ := at_pair id (fun i => Pivot.edge (F i)) cost bounds R ht x y xy
      (by simpa only [Fintype.card_fin,id_eq] using plan)
    refine ⟨(⟨roles,inj⟩ : Fin n ↪ _).trans f, fun u v e => arrow _ _ (arcs (u,v) e),?_⟩
    intro i j hj
    change f (roles i)=Adjacent.endpoint x y j
    change (roles i).elim some (fun _ => none)=some j at hj
    cases h : roles i with
    | inl v =>
      rw [h] at hj; obtain rfl := Option.some.inj hj
      cases v
      · exact fx
      · exact fy
    | inr v => rw [h] at hj; cases hj

/-- External sizes after removing both pivots, for a host of order M with
x→y and outdegrees dx,dy. -/
abbrev limits (M dx dy : ℕ) : Adjacent.Port → ℕ := four (M-1-dx) (dx-1) (M-2-dy) dy

theorem pool_card {M : ℕ} {R : Fin M → Fin M → Prop} (ht : Tournament R)
    {x y : Fin M} (xy : R x y) (p : Adjacent.Port) :
    (Adjacent.pool R x y p).card=limits M (nb R x).card (nb R y).card p := by
  classical
  have xdeg := RootDegrees.degree_total R ht x
  have ydeg := RootDegrees.degree_total R ht y
  simp only [Fintype.card_fin] at xdeg ydeg
  have yx := ((ht _ _).mp xy).2
  rcases p with ⟨(_|_),(_|_)⟩ <;>
    simp only [Adjacent.pool,Adjacent.endpoint,Bool.false_eq_true,Bool.true_eq,if_true,if_false,limits,four]
  · rw [@erase_eq_of_not_mem _ (Classical.decEq _) _ _ (fun h => yx ((mem_nb (rev R) x y).mp h))]
    omega
  · rw [@card_erase_of_mem _ _ _ (Classical.decEq _) ((mem_nb R x y).mpr xy)]
  · rw [@card_erase_of_mem _ _ _ (Classical.decEq _) ((mem_nb (rev R) y x).mpr xy)]
    omega
  · rw [@erase_eq_of_not_mem _ (Classical.decEq _) _ _ (fun h => yx ((mem_nb R y x).mp h))]

/-- A crossing arc also exists for odd host orders if the guaranteed
outdegree and indegree are both at most half the order, rounded down. -/
theorem crossing_floor {M k : ℕ} (positive : 0<k) (room : 2*k≤M)
    (R : Fin M → Fin M → Prop) (ht : Tournament R) :
    ∃ x y,R x y ∧ k≤(nb R x).card ∧ k≤(nb (rev R) y).card := by
  classical
  have total (v) := RootDegrees.degree_total R ht v
  simp only [Fintype.card_fin] at total
  by_cases large : ∃ a,M-1-k<(nb R a).card
  · obtain ⟨a,da⟩ := large
    obtain ⟨b,_,_,db⟩ := Attachment.degrees_on (rev R) (tournament_reverse ht) univ 0 k (by simp; omega)
    change k≤(nb (rev R) b).card at db
    have high : k≤(nb R a).card := by omega
    by_contra no
    have sub : nb R a⊆nb R b := by
      intro w hw
      have aw := (mem_nb _ _ _).mp hw
      have tw := total w
      have notLow : (nb (rev R) w).card<k := by
        by_contra! le; exact no ⟨a,w,aw,high,le⟩
      have ne : b≠w := by rintro rfl; omega
      exact (mem_nb R _ _).mpr ((ht b w).mpr ⟨ne,fun wb => no ⟨w,b,wb,by omega,db⟩⟩)
    have bound := card_le_card sub
    have tb := total b
    omega
  · push_neg at large
    obtain ⟨x,_,_,dx⟩ := Attachment.degrees_on R ht univ 0 k (by simp; omega)
    change k≤(nb R x).card at dx
    obtain ⟨y,mem⟩ := card_pos.mp (show 0<(nb R x).card by omega)
    have ty := total y
    have cap := large y
    exact ⟨x,y,(mem_nb _ _ _).mp mem,dx,by omega⟩

/-- Either one of the two degrees admits a one-pivot rule, or their ordered
pair admits a certified branch order on this very arc. -/
theorem by_crossing {X K J : Type} {D : X → X → Prop} (P : K → Pivot.Rule D) (A : J → Rule D)
    (M k : ℕ) (pos : 0<k) (room : 2*k≤M)
    (cover : ∀ h l : Fin M,k≤h.val → l.val+k<M →
      (∃ k,(P k).outgoing≤h.val ∧ h.val+(P k).incoming<M) ∨
      (∃ k,(P k).outgoing≤l.val ∧ l.val+(P k).incoming<M) ∨
      ∃ j,∀ p,(A j).need p≤limits M h.val l.val p) : Universal D M := by
  apply Pivot.of_exact
  intro R ht
  obtain ⟨x,y,xy,hx,hy⟩ := crossing_floor pos room R ht
  have dx := RootDegrees.degree_total R ht x
  have dy := RootDegrees.degree_total R ht y
  simp only [Fintype.card_fin] at dx dy
  rcases cover ⟨(nb R x).card,by omega⟩ ⟨(nb R y).card,by omega⟩ hx (by dsimp; omega) with a|b|both
  · obtain ⟨k,ho,hi⟩ := a
    exact (P k).realize R ht x (by dsimp at hi; omega) ho
  · obtain ⟨k,ho,hi⟩ := b
    exact (P k).realize R ht y (by dsimp at hi; omega) ho
  · obtain ⟨j,ok⟩ := both
    exact (A j).realize R ht x y xy fun p => (ok p).trans_eq (pool_card ht xy p).symm

end SumnerLocal.ThreeArmBounds.AdaptiveReserve.PortOrder
