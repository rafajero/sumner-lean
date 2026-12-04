import Sumner_InputTree

namespace SumnerLocal.ThreeArmBounds.SignedTree
open Finset MixedBrooms
open scoped Classical BigOperators

/-- Slots required by the arborescence embedding in addition to the original
    vertices of one backward component. A singleton costs zero. -/
noncomputable def demand (T : SignedTree) (h : T.Heads) : ℕ := (T.component h).tips.card - 1
noncomputable def totalDemand (T : SignedTree) : ℕ := ∑ h : T.Heads, T.demand h

private theorem sigma_card {H : Type} [Fintype H] (B : H → Type) [∀ h, Fintype (B h)] :
    Fintype.card (Σ h, B h) = ∑ h, Fintype.card (B h) := by
  classical
  have allPairs : (univ : Finset (Σ h, B h)) = univ.sigma (fun h => (univ : Finset (B h))) := by
    ext z; simp
  simpa only [card_sigma,card_univ] using congrArg Finset.card allPairs

private noncomputable def sigmaAt {H : Type} (B : H → Type) (h : H) : {z : Sigma B // z.1 = h} ≃ B h where
  toFun := fun ⟨⟨_,i⟩,eq⟩ => eq ▸ i
  invFun := fun i => ⟨⟨h,i⟩,rfl⟩
  left_inv := by rintro ⟨⟨k,i⟩,eq⟩; cases eq; rfl
  right_inv := fun _ => rfl

namespace Padding
variable {T : SignedTree}

/-- The fiber is the disjoint sum of the original component and the dummies
    actually assigned to this head. -/
noncomputable def splitFiber (P : T.Padding) (s : T.Source) (h : T.Heads) :
    P.Fiber s h ≃ (T.Part h ⊕ {j : P.Extra // P.atHead j = h}) where
  toFun := fun z => match z with
    | ⟨.inl x,hx⟩ => .inl ⟨x,congrArg Subtype.val hx⟩
    | ⟨.inr j,hj⟩ => .inr ⟨j,hj⟩
  invFun := fun z => match z with
    | .inl x => P.incl s h x
    | .inr j => ⟨.inr j.val,j.property⟩
  left_inv := by rintro ⟨x|j,hj⟩ <;> rfl
  right_inv := by rintro (x|j) <;> rfl

theorem capacity_iff (P : T.Padding) (s : T.Source) : P.Capacity s ↔
    ∀ h : T.Heads, T.demand h ≤ Fintype.card {j : P.Extra // P.atHead j = h} := by
  have count (h : T.Heads) := (Fintype.card_congr (P.splitFiber s h)).trans Fintype.card_sum
  constructor
  · intro good h
    have cap := good h
    rw [count] at cap; dsimp only [demand]; omega
  · intro good h
    rw [count]
    have cap := good h; dsimp only [demand] at cap; omega

/-- No assignment satisfying these separate component size requirements can
    use fewer extra vertices than the sum of the demands. -/
theorem demand_le_extra (P : T.Padding) (s : T.Source) (cap : P.Capacity s) :
    T.totalDemand ≤ Fintype.card P.Extra := by
  classical
  have count := (sigma_card (fun h : T.Heads => {j : P.Extra // P.atHead j = h})).symm.trans
    (Fintype.card_congr (Equiv.sigmaFiberEquiv P.atHead))
  rw [← count]
  exact sum_le_sum (fun h _ => (P.capacity_iff s).mp cap h)

end Padding

theorem root_demand (T : SignedTree) (s : T.Source) (h : T.Heads) (atRoot : h.val = T.root) :
    T.demand h = 0 := by
  have fixed (x : T.Part h) : x.val = T.root := (T.head_info s x.val).2.2.mp (x.property.trans atRoot)
  have small := Fintype.card_le_one_iff.mpr (fun x y : T.Part h => Subtype.ext ((fixed x).trans (fixed y).symm))
  have tips : (T.component h).tips.card ≤ Fintype.card (T.Part h) := (T.component h).tips.card_le_univ
  dsimp only [demand]; omega

/-- A dummy is an indexed slot in a particular backward component. -/
noncomputable def forkPadding (T : SignedTree) (s : T.Source) : T.Padding where
  Extra := Σ h : T.Heads, Fin (T.demand h)
  finite := inferInstance
  atHead := Sigma.fst
  nonroot := by
    rintro ⟨h,i⟩ eq
    exact (Nat.zero_le i.val |>.trans_lt i.isLt).ne' (T.root_demand s h eq)

theorem assigned_slots (T : SignedTree) (s : T.Source) (h : T.Heads) :
    Fintype.card {j : (T.forkPadding s).Extra // (T.forkPadding s).atHead j = h} = T.demand h :=
  (Fintype.card_congr (sigmaAt (fun k : T.Heads => Fin (T.demand k)) h)).trans (Fintype.card_fin _)

theorem fork_capacity (T : SignedTree) (s : T.Source) : (T.forkPadding s).Capacity s := by
  exact ((T.forkPadding s).capacity_iff s).mpr (fun h => (T.assigned_slots s h).ge)

theorem fork_extra_count (T : SignedTree) (s : T.Source) :
    Fintype.card (T.forkPadding s).Extra = T.totalDemand := by
  simpa only [Fintype.card_fin,totalDemand] using sigma_card (fun h : T.Heads => Fin (T.demand h))

/-- Exact test for whether *some independent allocation* satisfies both the
    component requirements and the outer greedy budget at the Sumner cutoff. -/
theorem feasible_iff (T : SignedTree) (s : T.Source) (n2 : 2 ≤ Fintype.card T.X) :
    (∃ P : T.Padding, P.Capacity s ∧ Fintype.card (P.flat s).Node+(P.flat s).tips.card
      ≤ 2*Fintype.card T.X-2+1) ↔ 2*T.totalDemand+1 ≤ T.supports.card := by
  constructor
  · rintro ⟨P,cap,room⟩
    have lower := P.demand_le_extra s cap
    have fit := (P.fits_sumner_iff s n2).mp room
    omega
  · intro budget
    refine ⟨T.forkPadding s,T.fork_capacity s,((T.forkPadding s).fits_sumner_iff s n2).mpr ?_⟩
    rwa [T.fork_extra_count s]

/-- Arbitrarily many forks are permitted, including in the same component. -/
theorem multiple_forks_sumner (T : SignedTree) (s : T.Source) (n2 : 2 ≤ Fintype.card T.X)
    (budget : 2*T.totalDemand+1 ≤ T.supports.card) {V : Type} [Fintype V]
    (R : V → V → Prop) (ht : Tournament R) (room : 2*Fintype.card T.X-2 ≤ Fintype.card V) :
    ∃ f : T.X ↪ V, ∀ u v, T.Arc u v → R (f u) (f v) := by
  apply (T.forkPadding s).at_sumner s (T.fork_capacity s) n2 _ R ht room
  rwa [T.fork_extra_count s]

theorem demand_at_one_component (T : SignedTree) (h : T.Heads)
    (others : ∀ k : T.Heads, k ≠ h → (T.component k).tips.card ≤ 1) : T.totalDemand = T.demand h := by
  classical
  apply sum_eq_single h
  · intro k _ different; have := others k different; dsimp only [demand]; omega
  · simp

theorem two_forks_in_one (T : SignedTree) (s : T.Source) (h : T.Heads)
    (three : (T.component h).tips.card = 3)
    (paths : ∀ k : T.Heads, k ≠ h → (T.component k).tips.card ≤ 1)
    (n2 : 2 ≤ Fintype.card T.X) (five : 5 ≤ T.supports.card) {V : Type} [Fintype V]
    (R : V → V → Prop) (ht : Tournament R) (room : 2*Fintype.card T.X-2 ≤ Fintype.card V) :
    ∃ f : T.X ↪ V, ∀ u v, T.Arc u v → R (f u) (f v) := by
  apply T.multiple_forks_sumner s n2 _ R ht room
  simpa only [T.demand_at_one_component h paths,demand,three] using five

end SumnerLocal.ThreeArmBounds.SignedTree

namespace SumnerLocal.ThreeArmBounds.Rooting
open MixedBrooms

theorem multiple_forks_on {W V : Type} [Fintype W] [Fintype V] {D : W → W → Prop}
    (a : Rooting D) (source : ∀ y, ¬D y a.root) (n2 : 2 ≤ Fintype.card W)
    (budget : 2*a.signed.totalDemand+1 ≤ a.signed.supports.card)
    (R : V → V → Prop) (ht : Tournament R) (room : 2*Fintype.card W-2 ≤ Fintype.card V) :
    ∃ f : W ↪ V, ∀ u v, D u v → R (f u) (f v) := by
  obtain ⟨f,arcs⟩ := a.signed.multiple_forks_sumner (a.signed_source source) n2 budget R ht room
  exact ⟨f,fun u v uv => arcs u v ((a.arcs_iff _ _).mpr uv)⟩

end SumnerLocal.ThreeArmBounds.Rooting
