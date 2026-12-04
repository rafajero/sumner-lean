import Mathlib.Combinatorics.Hall.Finite
import Sumner_PivotPieces

namespace SumnerLocal.ThreeArmBounds.Adjacent
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped BigOperators Classical

/-- First bit selects the endpoint of x→y; second bit selects outgoing arcs. -/
abbrev Port := Bool × Bool
abbrev Nodes (X : Port → Type) := Bool ⊕ (Σ p, X p)
def endpoint {V : Type} (x y : V) : Bool → V
  | false => x
  | true => y

noncomputable def pool {V : Type} [Fintype V] (R : V → V → Prop) (x y : V)
    (p : Port) : Finset V := by
  classical
  let z := endpoint x y p.1
  let other := endpoint y x p.1
  exact (if p.2 then nb R z else nb (rev R) z).erase other

/-- The model allows every attachment of the specified direction, so any labelled
tree using just its designated attachments maps into this relation. -/
def Arc {X : Port → Type} (D : ∀ p, X p → X p → Prop) : Nodes X → Nodes X → Prop
  | .inl i, .inl j => i=false ∧ j=true
  | .inr ⟨p,_⟩, .inl j => p.1=j ∧ p.2=false
  | .inl i, .inr ⟨q,_⟩ => q.1=i ∧ q.2=true
  | .inr ⟨p,u⟩, .inr ⟨q,v⟩ => if h : p=q then D q (h ▸ u) v else False

instance {X : Port → Type} (D : ∀ p, X p → X p → Prop) [∀ p, DecidableRel (D p)] :
    DecidableRel (Arc D) := by
  rintro (i|⟨p,u⟩) (j|⟨q,v⟩) <;> unfold Arc
  all_goals infer_instance

/-- Hall's condition groups all slots with the same neighborhood. -/
theorem allocate {P V : Type} [Fintype P] [DecidableEq V] (b : P → ℕ) (A : P → Finset V)
    (hall : ∀ U : Finset P, (∑ p ∈ U, b p) ≤ (U.biUnion A).card) :
    ∃ f : (Σ p, Fin (b p)) ↪ V, ∀ i, f i ∈ A i.1 := by
  classical
  let t := fun i : (Σ p, Fin (b p)) => A i.1
  have slots (S : Finset (Σ p, Fin (b p))) : S.card ≤ (S.biUnion t).card := by
    let U := S.image Sigma.fst
    calc
      S.card ≤ (U.sigma fun p => (univ : Finset (Fin (b p)))).card := card_le_card (by
        intro i hi
        exact mem_sigma.mpr ⟨mem_image_of_mem _ hi,mem_univ _⟩)
      _ = ∑ p ∈ U, b p := by simp
      _ ≤ (U.biUnion A).card := hall U
      _ = (S.biUnion t).card := by rw [Finset.image_biUnion]
  obtain ⟨f,inj,loc⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp slots
  exact ⟨⟨f,inj⟩,loc⟩

/-- A lower bound on one included neighborhood certifies a subset of ports.
The full Hall test also permits using the actual cardinality of their union. -/
theorem hall_of_limits {P V : Type} [DecidableEq V] (A : P → Finset V) (b c : P → ℕ)
    (numeric : ∀ S : Finset P, (∑ p ∈ S, b p)=0 ∨ ∃ i∈S, (∑ p ∈ S, b p)≤c i)
    (fits : ∀ i, c i≤(A i).card) :
    ∀ S : Finset P, (∑ p ∈ S, b p) ≤ (S.biUnion A).card := by
  intro S
  rcases numeric S with h | ⟨i,hi,h⟩
  · rw [h]; exact Nat.zero_le _
  · exact h.trans ((fits i).trans (card_le_card (fun _ hv => mem_biUnion.mpr ⟨i,hi,hv⟩)))

private theorem location {V : Type} [Fintype V] {R : V → V → Prop} (ht : Tournament R)
    {x y v : V} {p : Port} (h : v∈pool R x y p) :
    v≠x ∧ v≠y ∧ (if p.2 then R (endpoint x y p.1) v else R v (endpoint x y p.1)) := by
  classical
  rcases p with ⟨(_|_),(_|_)⟩
  · obtain ⟨vy,hv⟩ := mem_erase.mp h
    have vx : R v x := (mem_nb (rev R) _ _).mp hv
    exact ⟨((ht _ _).mp vx).1,vy,vx⟩
  · obtain ⟨vy,hv⟩ := mem_erase.mp h
    have xv := (mem_nb R _ _).mp hv
    exact ⟨((ht _ _).mp xv).1.symm,vy,xv⟩
  · obtain ⟨vx,hv⟩ := mem_erase.mp h
    have vy : R v y := (mem_nb (rev R) _ _).mp hv
    exact ⟨vx,((ht _ _).mp vy).1,vy⟩
  · obtain ⟨vx,hv⟩ := mem_erase.mp h
    have yv := (mem_nb R _ _).mp hv
    exact ⟨vx,((ht _ _).mp yv).1.symm,yv⟩

/-- Simultaneously fix both images and embed all four forests in disjoint pools. -/
theorem at_arc {V : Type} [Fintype V] [DecidableEq V] {X : Port → Type}
    (D : ∀ p, X p → X p → Prop) (b : Port → ℕ) (body : ∀ p, Universal (D p) (b p))
    (R : V → V → Prop) (ht : Tournament R) (x y : V) (xy : R x y)
    (hall : ∀ S : Finset Port, (∑ p ∈ S, b p) ≤ (S.biUnion (pool R x y)).card) :
    ∃ f : Nodes X ↪ V, f (.inl false)=x ∧ f (.inl true)=y ∧
      ∀ u v, Arc D u v → R (f u) (f v) := by
  classical
  obtain ⟨slot,member⟩ := allocate b (pool R x y) hall
  let g (p : Port) : Fin (b p) ↪ V :=
    ⟨fun i => slot ⟨p,i⟩,fun _ _ e => sigma_mk_injective (β := fun p => Fin (b p)) (slot.injective e)⟩
  have piece (p) := body p (fun i j => R (g p i) (g p j)) (tournament_pull ht (g p).injective)
    (by simp : b p ≤ Fintype.card (Fin (b p)))
  choose e rule using piece
  let forest : (Σ p, X p) ↪ V := ⟨fun s => g s.1 (e s.1 s.2),by
    rintro ⟨p,u⟩ ⟨q,v⟩ eq
    have same := slot.injective eq
    obtain rfl : p=q := congrArg Sigma.fst same
    obtain rfl : u=v := (e p).injective (sigma_mk_injective (β := fun p => Fin (b p)) same)
    rfl⟩
  have placed (p) (v : X p) := location ht (member ⟨p,e p v⟩)
  let pivot : Bool ↪ V := ⟨endpoint x y,by
    rintro (_|_) (_|_) eq
    · rfl
    · exact False.elim (((ht _ _).mp xy).1 eq)
    · exact False.elim (((ht _ _).mp xy).1 eq.symm)
    · rfl⟩
  let f := combine pivot forest (by
    rintro (_|_) ⟨p,v⟩
    · exact (placed p v).1.symm
    · exact (placed p v).2.1.symm)
  refine ⟨f,rfl,rfl,?_⟩
  rintro (i|⟨p,u⟩) (j|⟨q,v⟩) h
  · obtain ⟨rfl,rfl⟩ := h; exact xy
  · obtain ⟨rfl,out⟩ := h
    simpa only [out,if_true,Bool.true_eq] using (placed q v).2.2
  · obtain ⟨rfl,into⟩ := h
    simpa only [into,Bool.false_eq_true,if_false] using (placed p u).2.2
  · by_cases eq : p=q
    · subst q; exact rule p u v (by simpa [Arc] using h)
    · simp [Arc,eq] at h

/-- Transfer the fixed images and every original arrow through an explicit labelling. -/
theorem labelled {V T : Type} [Fintype V] [DecidableEq V] {X : Port → Type}
    (G : T → T → Prop) (D : ∀ p, X p → X p → Prop) (b : Port → ℕ)
    (body : ∀ p, Universal (D p) (b p)) (i : T ↪ Nodes X)
    (arcs : ∀ u v, G u v → Arc D (i u) (i v))
    (s t : T) (hs : i s=.inl false) (ht' : i t=.inl true)
    (R : V → V → Prop) (ht : Tournament R) (x y : V) (xy : R x y)
    (hall : ∀ S : Finset Port, (∑ p ∈ S, b p) ≤ (S.biUnion (pool R x y)).card) :
    ∃ f : T ↪ V, f s=x ∧ f t=y ∧ ∀ u v, G u v → R (f u) (f v) := by
  obtain ⟨f,fx,fy,edges⟩ := at_arc D b body R ht x y xy hall
  exact ⟨i.trans f,by change f (i s)=x; rw [hs,fx],by change f (i t)=y; rw [ht',fy],
    fun u v h => edges _ _ (arcs u v h)⟩

end SumnerLocal.ThreeArmBounds.Adjacent
