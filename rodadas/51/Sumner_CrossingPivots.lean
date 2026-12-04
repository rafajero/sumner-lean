import Sumner_AdaptiveReserve

namespace SumnerLocal.ThreeArmBounds.AdaptiveReserve
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

/-- In every even tournament an arc goes from a vertex of large outdegree to
a vertex of large indegree. -/
theorem crossing (m : ℕ) (pos : 0<m) (R : Fin (2*m) → Fin (2*m) → Prop) (ht : Tournament R) :
    ∃ x y, R x y ∧ m≤(nb R x).card ∧ m≤(nb (rev R) y).card := by
  classical
  obtain ⟨a,_,_,da⟩ := Attachment.degrees_on R ht univ 0 m (by simp; omega)
  obtain ⟨b,_,_,db⟩ := Attachment.degrees_on (rev R) (tournament_reverse ht) univ 0 m (by simp; omega)
  change m≤(nb R a).card at da
  change m≤(nb (rev R) b).card at db
  have total (v : Fin (2*m)) := RootDegrees.degree_total R ht v
  simp only [Fintype.card_fin] at total
  by_contra no
  have sub : nb R a⊆nb R b := by
    intro w hw
    have aw := (mem_nb _ _ _).mp hw
    have tw := total w
    have high : m≤(nb R w).card := by
      by_contra! low; exact no ⟨a,w,aw,da,by omega⟩
    have tb := total b
    have different : b≠w := by rintro rfl; omega
    exact (mem_nb R _ _).mpr ((ht b w).mpr ⟨different,fun wb => no ⟨w,b,wb,high,db⟩⟩)
  have h := card_le_card sub
  have tb := total b
  omega

/-- Release the first reservation after its branch is embedded. Only its
actual cardinality is charged against the second pool. -/
theorem two_steps {V : Type} [DecidableEq V] (size cost : Bool → ℕ) (pools : Bool → Finset V)
    (first : cost false≤(pools false).card)
    (second : size false + cost true≤(pools true).card) :
    Policy size cost pools 2 univ ∅ := by
  refine ⟨false,mem_univ _,pools false,by simp,first,?_⟩
  intro T _ used
  refine ⟨true,by decide,pools true \ T,by simp,?_,?_⟩
  · have gap := le_card_sdiff T (pools true)
    omega
  · intro _ _ _
    change ((univ.erase false).erase true : Finset Bool)=∅
    decide

def Parts (U W : Type) : Bool → Type
  | false => U
  | true => W

instance {U W : Type} [Fintype U] [Fintype W] (b : Bool) : Fintype (Parts U W b) := by
  cases b
  · exact inferInstanceAs (Fintype U)
  · exact inferInstanceAs (Fintype W)

def sides : Bool → Adjacent.Port
  | false => (false,true)
  | true => (true,false)

def bodies {U W : Type} (D : U → U → Prop) (E : W → W → Prop) :
    ∀ i,Parts U W i → Parts U W i → Prop
  | false => D
  | true => E

/-- Two arbitrary forests at opposite ports of a directed pivot edge. -/
theorem two_forests {U W : Type} [Fintype U] [Fintype W] (D : U → U → Prop) (E : W → W → Prop)
    (a b m : ℕ) (fore : Universal D a) (back : Universal E b) (pos : 0<m)
    (roomA : a≤m-1) (roomB : Fintype.card U+b≤m-1) :
    Universal (Arc sides (bodies D E)) (2*m) := by
  apply Pivot.of_exact
  intro R ht
  classical
  obtain ⟨x,y,xy,dx,dy⟩ := crossing m pos R ht
  let cost := fun i : Bool => if i then b else a
  have branch (i) : Universal (bodies D E i) (cost i) := by
    cases i
    · exact @fore
    · exact @back
  have first : cost false≤(Adjacent.pool R x y (sides false)).card := by
    simp only [cost, sides, Adjacent.pool, Adjacent.endpoint, Bool.false_eq_true, Bool.true_eq, if_true, if_false]
    rw [@card_erase_of_mem _ _ _ (Classical.decEq _) ((mem_nb R x y).mpr xy)]
    omega
  have sizeU : Fintype.card (Parts U W false)=Fintype.card U := rfl
  have second : Fintype.card (Parts U W false)+cost true≤(Adjacent.pool R x y (sides true)).card := by
    simp only [cost, sides, Adjacent.pool, Adjacent.endpoint, Bool.false_eq_true, Bool.true_eq, if_true, if_false]
    rw [sizeU, @card_erase_of_mem _ _ _ (Classical.decEq _) ((mem_nb (rev R) y x).mpr xy)]
    omega
  obtain ⟨f,_,_,edges⟩ := at_pair sides (bodies D E) cost branch R ht x y xy
    (two_steps _ _ _ first second)
  exact ⟨f,edges⟩

end SumnerLocal.ThreeArmBounds.AdaptiveReserve
