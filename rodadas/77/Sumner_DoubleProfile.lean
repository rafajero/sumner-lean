import Sumner_DoubleGate

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

def Adj (i j : Fin 17) : Prop := Tree i j ∨ Tree j i
instance : DecidableRel Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
def prior (i : Fin 17) : Fin 17 := ([0,0,1,2,3,4,5,6,7,0,0,0,2,6,8,8,8] : List (Fin 17)).get! i.val

private theorem parent_order :
    (∀ i : Fin 17, i≠0 → (prior i).val<i.val ∧ Adj (prior i) i) ∧
    (∀ i j : Fin 17, j≤i → Adj i j → j=prior i) := by decide

theorem orientation : ∀ i j : Fin 17, Tree i j → ¬Tree j i := by decide

theorem root_connected (v : Fin 17) : Relation.ReflTransGen Adj 0 v := by
  have every (k : ℕ) : ∀ i : Fin 17, i.val=k → Relation.ReflTransGen Adj 0 i := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      by_cases zero : i=0
      · subst i; exact .refl
      · obtain ⟨lt,edge⟩ := parent_order.1 i zero
        exact (ih (prior i).val (hi ▸ lt) (prior i) rfl).tail edge
  exact every v.val v rfl

/-- Every nonempty induced subgraph has a vertex of degree at most one.
In particular there is no undirected simple cycle. -/
theorem tree_acyclic (S : Finset (Fin 17)) (h : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, Adj i j → Adj i k → j=k := by
  refine ⟨S.max' h,S.max'_mem h,?_⟩
  intro j hj k hk ej ek
  exact (parent_order.2 _ _ (S.le_max' j hj) ej).trans (parent_order.2 _ _ (S.le_max' k hk) ek).symm

noncomputable def inDegree (v : Fin 17) := (univ.filter (fun z => Tree z v)).card
noncomputable def outDegree (v : Fin 17) := (univ.filter (Tree v)).card
noncomputable def leafCount := (univ.filter (fun v : Fin 17 => (univ.filter (Adj v)).card=1)).card

theorem size_profile : leafCount=8 ∧ 10≤17 ∧ 4<leafCount ∧ 17+4≤3*leafCount ∧ 5≤17-leafCount ∧
    32=2*17-2 := by decide

private def Has (v a b c d : Fin 17) := v=a ∨ v=b ∨ v=c ∨ v=d
private instance (v a b c d) : Decidable (Has v a b c d) := by unfold Has; infer_instance

private theorem no_four_span : ∀ a b c d : Fin 17, Has 0 a b c d → Has 8 a b c d →
    Adj a b → (Adj a c ∨ Adj b c) → (Adj a d ∨ Adj b d ∨ Adj c d) → False := by decide

private theorem has_of_image (u : Fin 4 → Fin 17) {v : Fin 17} (hv : ∃ i, u i=v) :
    Has v (u 0) (u 1) (u 2) (u 3) := by
  obtain ⟨i,rfl⟩ := hv
  have all : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases all i with rfl|rfl|rfl|rfl <;> simp [Has]

/-- Even before requiring injectivity and the no-cross-edge clause, the two degree
conditions force vertices 0 and 8 into the connected four-set. -/
theorem four_obstruction :
    ¬∃ u : Fin 4 → Fin 17,
      (∀ i : Fin 4, i.val≠0 → ∃ j : Fin 4, j.val<i.val ∧ Adj (u j) (u i)) ∧
      ∃ A : Finset (Fin 17), (∀ x ∈ A, inDegree x=1) ∧
        (∀ y, (∀ i, y≠u i) → y∉A → outDegree y=1) := by
  rintro ⟨u,connected,A,inside,outside⟩
  have forced (v : Fin 17) (di : inDegree v≠1) (do' : outDegree v≠1) : ∃ i,u i=v := by
    by_contra! miss
    by_cases mem : v∈A
    · exact di (inside v mem)
    · exact do' (outside v (fun i => (miss i).symm) mem)
  have p := has_of_image u (forced 0 (by decide) (by decide))
  have r := has_of_image u (forced 8 (by decide) (by decide))
  obtain ⟨a,ha,ea⟩ := connected 1 (by decide)
  obtain ⟨b,hb,eb⟩ := connected 2 (by decide)
  obtain ⟨c,hc,ec⟩ := connected 3 (by decide)
  have pa : a=0 := (by decide : ∀ j : Fin 4,j.val<1 → j=0) a ha
  have pb := (by decide : ∀ j : Fin 4,j.val<2 → j=0 ∨ j=1) b hb
  have pc := (by decide : ∀ j : Fin 4,j.val<3 → j=0 ∨ j=1 ∨ j=2) c hc
  apply no_four_span _ _ _ _ p r (pa ▸ ea)
  · rcases pb with rfl|rfl <;> first | exact Or.inl eb | exact Or.inr eb
  · rcases pc with rfl|rfl|rfl <;> first | exact Or.inl ec | exact Or.inr (Or.inl ec) | exact Or.inr (Or.inr ec)

theorem tournament : ∀ u v : Fin 32, Host u v ↔ u≠v ∧ ¬Host v u := by decide

theorem nonregular : (univ.filter (Host 0)).card=6 ∧
    (univ.filter (Host 0)).card≠17-1 ∧ (univ.filter (Host 0)).card≠17-2 := by decide

/-- One cyclic order and all its one-vertex shortcuts give spanning directed cycles
after every deletion. -/
noncomputable def route (e : Fin 32) (i : Fin 31) : Fin 32 :=
  let common : List (Fin 32) := [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  let tail : List (Fin 32) := [0,4,2,1,3,6,5,7,8]
  ((common ++ tail).erase e).get! i.val

private theorem routes :
    (∀ e i, route e i≠e ∧ Host (route e i) (route e (i+1))) ∧
    (∀ e v : Fin 32, v≠e → ∃ i, route e i=v) := by decide

private theorem orbit : ∀ i j : Fin 31, ∃ k : Fin 31, (fun t : Fin 31 => t+1)^[k.val] i=j := by decide

/-- Every nontrivial directed cut still has an incoming arc after deleting at most
one vertex, in the quantifier order of the residual H3 statement. -/
theorem cut_of_route (R : Fin 32 → Fin 32 → Prop)
    (edge : ∀ e i, R (route e i) (route e (i+1))) (S U : Finset (Fin 32)) (small : S.card≤1) (disjoint : Disjoint S U)
    (occupied : U.Nonempty) (proper : S ∪ U≠univ) :
    ∃ u∈U, ∃ v, v∉S ∧ v∉U ∧ R v u := by
  classical
  obtain ⟨a,ha⟩ := occupied
  have outside : ∃ b, b∉S ∧ b∉U := by
    by_contra! block
    apply proper
    apply eq_univ_of_forall
    intro v
    by_cases h : v∈S
    · exact mem_union_left _ h
    · exact mem_union_right _ (block v h)
  obtain ⟨b,hbs,hb⟩ := outside
  have choose : ∃ e : Fin 32, a≠e ∧ b≠e ∧ ∀ v∈S, v=e := by
    by_cases nonempty : S.Nonempty
    · obtain ⟨e,he⟩ := nonempty
      exact ⟨e,fun eq => Finset.disjoint_left.mp disjoint he (eq ▸ ha),
        fun eq => hbs (eq.symm ▸ he),fun v hv => card_le_one.mp small _ hv _ he⟩
    · obtain ⟨e,he⟩ := (by decide : ∀ a b : Fin 32, ∃ e : Fin 32, a≠e ∧ b≠e) a b
      exact ⟨e,he.1,he.2,fun v hv => False.elim (nonempty ⟨v,hv⟩)⟩
  obtain ⟨e,ae,be,removed⟩ := choose
  obtain ⟨ia,hia⟩ := routes.2 e a ae
  obtain ⟨ib,hib⟩ := routes.2 e b be
  by_contra absent
  have back (i : Fin 31) (yes : route e (i+1)∈U) : route e i∈U := by
    by_contra no
    exact absent ⟨_,yes,_,fun v => (routes.1 e i).1 (removed _ v),no,edge e i⟩
  have go (k : ℕ) (i : Fin 31) :
      route e ((fun t : Fin 31 => t+1)^[k] i)∈U → route e i∈U := by
    induction k generalizing i with
    | zero => exact id
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact fun yes => back i (ih (i+1) yes)
  obtain ⟨k,hk⟩ := orbit ib ia
  exact hb (hib ▸ go k.val ib (hk.symm ▸ (hia.symm ▸ ha)))

theorem robust_cut (S U : Finset (Fin 32)) (small : S.card≤1) (disjoint : Disjoint S U)
    (occupied : U.Nonempty) (proper : S ∪ U≠univ) :
    ∃ u∈U, ∃ v, v∉S ∧ v∉U ∧ Host v u :=
  cut_of_route Host (fun e i => (routes.1 e i).2) S U small disjoint occupied proper

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17
