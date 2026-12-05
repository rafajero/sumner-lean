import Sumner_DeepSites

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.DeepSites
open Finset Sites
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

private theorem map_place {A B : Type} (F : A → B) (f : Fin 10 → A) (q : Fin 10)
    (path : List (Fin 10)) (z : A) : (fun i => F (place f q path z i))=place (fun i => F (f i)) q path (F z) := by
  induction path generalizing f q with
  | nil => funext i; by_cases h : i=q <;> simp [place,h]
  | cons w ws ih =>
    change (fun i => F (place _ w ws z i))=place _ w ws (F z)
    rw [ih]
    apply congrArg (fun g : Fin 10 → B => place g w ws (F z))
    funext i; split_ifs <;> rfl

private theorem values_place {A : Type} (P : A → Prop) (f : Fin 10 → A) (q : Fin 10)
    (path : List (Fin 10)) (z : A) (values : ∀ i, P (f i)) (last : P z) :
    ∀ i, P (place f q path z i) := by
  induction path generalizing f q with
  | nil => intro i; by_cases h : i=q <;> simp [place,h,last,values]
  | cons _ _ ih =>
    apply ih
    intro i; split_ifs <;> apply values

/-- The 22 outside sites have three distinct orientation profiles towards the
original ten core sites. A single displacement chain uses only one outside site. -/
def representative (v : Fin 32) : Fin 32 :=
  if v.val<10 then v else if v.val<13 then 10 else if v.val<26 then 13 else 26

theorem representative_legal (q : Fin 10) (path : List (Fin 10)) (z : Fin 32)
    (legal : ∀ i j, edge i j → Deep (place straight q path z i) (place straight q path z j)) :
    ∀ i j, edge i j → Deep (place straight q path (representative z) i)
      (place straight q path (representative z) j) := by
  have fixes : (fun i => representative (straight i))=straight := funext (by decide)
  have mapping := map_place representative straight q path z
  rw [fixes] at mapping
  have values := values_place (fun v : Fin 32 => v.val<10 ∨ v=z) straight q path z
    (fun i => Or.inl i.isLt) (Or.inr rfl)
  have profiles : ∀ u v : Fin 32, (u.val<10 ∨ v.val<10) → Deep u v →
      Deep (representative u) (representative v) := by decide
  have loops : ∀ v : Fin 32, ¬ Deep v v := by decide
  intro i j ij
  have arc := legal i j ij
  rw [← congrFun mapping i,← congrFun mapping j]
  apply profiles _ _ _ arc
  rcases values i with small | eq
  · exact Or.inl small
  rcases values j with small | eq'
  · exact Or.inr small
  · exact False.elim (loops z (by simpa only [eq,eq'] using arc))

private noncomputable def mobilePool (q : Fin 10) := ({2,3,4,5,6,7,8} : Finset (Fin 10)).erase q
private def coreEdges : List (Fin 10 × Fin 10) := [(0,1),(2,1),(2,3),(4,3),(4,5),(6,5),(6,7),(8,7),(8,9)]
private noncomputable def checkEdges (g : State) : Bool := coreEdges.all (fun e => decide (Deep (g e.1) (g e.2)))
private theorem check_of_legal (g : State) (edges : ∀ i j, edge i j → Deep (g i) (g j)) :
    checkEdges g=true := by
  have test : ∀ e ∈ coreEdges, edge e.1 e.2 := by decide
  exact List.all_eq_true.mpr (fun e he => decide_eq_true (edges _ _ (test e he)))

def minimum (q : Fin 10) : ℕ := (chosen q).1.length+1
theorem minimum_values :
    [minimum 2,minimum 3,minimum 4,minimum 5,minimum 6,minimum 7,minimum 8]=[3,4,3,5,4,2,4] := by decide

private theorem short_table : ∀ q : Fin 10, 2 ≤ q.val ∧ q.val ≤ 8 →
    ∀ rest ∈ tails (minimum q-2) (mobilePool q), ∀ z ∈ ([10,13,26] : List (Fin 32)),
      checkEdges (place straight q rest z)=false := by decide

/-- Each witness in seven_routes is shortest among all simple chains that keep
the three parents fixed. Any legal such chain already needs this many moved labels. -/
theorem shortest (q : Fin 10) (moving : 2 ≤ q.val ∧ q.val ≤ 8) (path : List (Fin 10)) (z : Fin 32)
    (simple : (q::path).Nodup) (safe : ∀ w ∈ path, ∀ l, parent l ≠ w) (freeZ : 10 ≤ z.val)
    (edges : ∀ i j, edge i j → Deep (place straight q path z i) (place straight q path z j)) :
    minimum q ≤ path.length+1 := by
  by_contra! short
  obtain ⟨absent,distinct⟩ := List.nodup_cons.mp simple
  have pool : ∀ w ∈ path, w ∈ mobilePool q := by
    intro w hw
    have mobile : ∀ u : Fin 10, (∀ l, parent l ≠ u) → u ∈ ({2,3,4,5,6,7,8} : Finset (Fin 10)) := by decide
    exact mem_erase.mpr ⟨fun e => absent (e ▸ hw),mobile w (safe w hw)⟩
  have row := (mem_tails (minimum q-2) (mobilePool q) path).mpr ⟨distinct,pool,by omega⟩
  have rep : ∀ y : Fin 32, 10 ≤ y.val → representative y ∈ ([10,13,26] : List (Fin 32)) := by decide
  have bad := short_table q moving path row _ (rep z freeZ)
  have yes := check_of_legal _ (representative_legal q path z edges)
  rw [yes] at bad
  contradiction

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.DeepSites
