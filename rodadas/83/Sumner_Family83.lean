import Sumner_TreePivots
import Sumner_DoubleProfile

namespace SumnerLocal.ThreeArmBounds.Pivot.Family83
open Finset MixedBrooms SinkExtension LeafHall.Exchange
set_option maxHeartbeats 25000000
set_option maxRecDepth 60000

def base : List (ℕ × ℕ) :=
  [(1,0),(2,1),(2,3),(3,4),(5,4),(6,5),(6,7),(7,8),(0,9),(0,10),(11,0),(12,2),(13,6),(8,14),(8,15),(16,8)]
def extra : ℕ → List (ℕ × ℕ)
  | 0 => []
  | t+1 => (17+2*t,0) :: (8,18+2*t) :: extra t
def arcs (t : ℕ) := base ++ extra t
def tree (t : ℕ) (x y : Fin (17+2*t)) := (x.val,y.val)∈arcs t
instance (t) : DecidableRel (tree t) := fun _ _ => inferInstanceAs (Decidable (_∈arcs t))
theorem original26 : Universal Forced17.Tree 26 := by
  intro V _ R ht size
  obtain ⟨f,ok⟩ := Round83Pivots.bound26 R ht size
  exact ⟨f,fun i j h => ok i j ((by decide : ∀ i j, Forced17.Tree i j → edge Round83Pivots.g0 i j) _ _ h)⟩
theorem first36 : Universal (tree 2) 36 := by
  intro V _ R ht size
  obtain ⟨f,ok⟩ := Round83Pivots.bound36 R ht size
  exact ⟨f,fun i j h => ok i j ((by decide : ∀ i j, tree 2 i j → edge Round83Pivots.g27 i j) _ _ h)⟩

/-- Projection to the undirected 0--8 spine. All other vertices are pendant. -/
def site (v : ℕ) := if v≤8 then v else if v≤11 then 0 else if v=12 then 2 else
  if v=13 then 6 else if v≤16 then 8 else if (v-17)%2=0 then 0 else 8

def depth (r x : ℕ) := if r=x then 0 else (site r-site x)+(site x-site r)+
  (if r≤8 then 0 else 1)+(if x≤8 then 0 else 1)

/-- A finite certificate of a shortest-path metric on every connected graph:
a step toward the root exists, and an edge decreases the height by at most one. -/
inductive Steps {V : Type} (E : V → V → Prop) : V → V → ℕ → Prop where
  | nil (x) : Steps E x x 0
  | cons {x y z k} : E x y → Steps E y z k → Steps E x z (k+1)

theorem shortest {V : Type} (E : V → V → Prop) (r : V) (h : V → ℕ)
    (zero : h r=0) (toward : ∀ x, x≠r → ∃ y, E x y ∧ h y+1=h x)
    (lip : ∀ x y, E x y → h x≤h y+1) (x : V) :
    Steps E x r (h x) ∧ ∀ k, Steps E x r k → h x≤k := by
  have upper (n : ℕ) : ∀ v, h v=n → Steps E v r n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v e
      by_cases vr : v=r
      · subst v; rw [←e,zero]; exact .nil r
      · obtain ⟨u,edge,lt⟩ := toward v vr
        have step := Steps.cons edge (ih (h u) (by omega) u rfl)
        exact (lt.trans e) ▸ step
  have lower {v u k} (walk : Steps E v u k) : h v ≤ h u + k := by
    induction walk with
    | nil => omega
    | cons edge _ ih => have z := lip _ _ edge; omega
  exact ⟨upper _ x rfl,fun _ walk => by simpa [zero] using lower walk⟩

def adj (t : ℕ) (x y : Fin (17+2*t)) := tree t x y ∨ tree t y x
instance (t) : DecidableRel (adj t) := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def metricTest (t : ℕ) := ∀ r : Fin (17+2*t), depth r.val r.val=0 ∧
   (∀ x : Fin (17+2*t), x≠r → ∃ y, adj t x y ∧ depth r.val y.val+1=depth r.val x.val) ∧
   ∀ x y, adj t x y → depth r.val x.val≤depth r.val y.val+1
instance (t) : Decidable (metricTest t) := by unfold metricTest; infer_instance

theorem metrics : metricTest 0 ∧ metricTest 1 ∧ metricTest 2 := by decide

noncomputable def incoming (t r : ℕ) (rev : Bool) (v : ℕ) := ((arcs t).filter fun e =>
  let a := if rev then e.2 else e.1
  let b := if rev then e.1 else e.2
  decide (b=v ∧ depth r b<depth r a)).length

/-- For a component of the up-forest this is |edges| + sources - 1.
Every indegree d contributes d to edge count and max(d-1,0) to branching. -/
noncomputable def score (t : ℕ) (r : Fin (17+2*t)) (rev : Bool) :=
  ((List.range (17+2*t)).map fun v => let d := incoming t r.val rev v; d+(d-1)).sum
def minimumTest (t a b : ℕ) := (∀ r, a≤score t r false ∧ b≤score t r true) ∧
  score t ⟨12,by omega⟩ false=a ∧ score t ⟨9,by omega⟩ true=b
noncomputable instance (t a b) : Decidable (minimumTest t a b) := by unfold minimumTest; infer_instance

theorem minimum0 : minimumTest 0 5 8 := by decide
theorem minimum1 : minimumTest 1 7 10 := by decide
theorem minimum2 : minimumTest 2 9 12 := by decide
theorem cutoff : (∃ r, score 0 r false≤8) ∧ (∃ r, score 1 r false≤8) ∧
    ∀ r, 8<score 2 r false ∧ 8<score 2 r true := by
  refine ⟨⟨12,minimum0.2.1.le.trans (by decide)⟩,⟨12,minimum1.2.1.le.trans (by decide)⟩,fun r => ?_⟩
  have p := minimum2.1 r
  omega

end SumnerLocal.ThreeArmBounds.Pivot.Family83
