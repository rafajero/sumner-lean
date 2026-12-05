import Sumner_PathSlide
import Sumner_TightExit

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange
open Finset
open scoped Classical
variable {H L V : Type} [Fintype H] [Fintype L] [Fintype V]

/-- Each intermediate vertex has no attached leaves. Its incident edges to
the occupied core must be legal after the move. Repeated states are allowed. -/
inductive Reach (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (G : Gap H V) :
    Gap H V → Prop where
  | start : Reach D R p G G
  | step {A : Gap H V} (prior : Reach D R p G A) (w : H) (adj : D A.hole w ∨ D w A.hole)
      (old : ∀ i, p i ≠ A.hole) (new : ∀ i, p i ≠ w) (legal : (A.pass w).Sound D R) :
      Reach D R p G (A.pass w)

/-- The unoccupied sites and all parent images relevant to leaves stay
unchanged throughout the propagation. There is one deletion at the end. -/
theorem common_board (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (G T : Gap H V) (walk : Reach D R p G T) : T.options R p s=G.options R p s := by
  induction walk with
  | start => rfl
  | step _ w _ old new _ ih => exact (Gap.options_pass _ R p s w old new).trans ih

noncomputable def exits (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (G : Gap H V) :
    Finset V := univ.filter (fun z => ∃ T : Gap H V, Reach D R p G T ∧
      T.Sound D R ∧ (∀ i, p i ≠ T.hole) ∧ T.CanClose D R z)

/-- Every geometric exit yields a genuine embedding with exactly the predicted board. -/
theorem realize_exit (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (irr : ∀ i, ¬D i i) (G : Gap H V) {z : V} (hz : z ∈ exits D R p G) :
    ∃ g : H ↪ V, (∀ i j, D i j → R (g i) (g j)) ∧
      board R p s g=drop (G.options R p s) z := by
  obtain ⟨T,walk,sound,safe,legal⟩ := (mem_filter.mp hz).2
  refine ⟨T.close z legal.1,T.close_edges D R irr sound legal,?_⟩
  rw [T.close_board R p s safe legal.1,common_board D R p s G T walk]

/-- Starting with any embedded core, a global maximizer exists. -/
theorem exists_maximizer (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (f₀ : H ↪ V) (base : ∀ i j, D i j → R (f₀ i) (f₀ j)) :
    ∃ f : H ↪ V, (∀ i j, D i j → R (f i) (f j)) ∧
      ∀ g : H ↪ V, (∀ i j, D i j → R (g i) (g j)) → rank (board R p s g) ≤ rank (board R p s f) := by
  classical
  let P (k : ℕ) := ∃ f : H ↪ V, (∀ i j, D i j → R (f i) (f j)) ∧ rank (board R p s f)=k
  have bound (g : H ↪ V) : rank (board R p s g) ≤ Fintype.card L := Nat.findGreatest_le _
  obtain ⟨f,good,eq⟩ := Nat.findGreatest_spec (P:=P) (bound f₀) ⟨f₀,base,rfl⟩
  refine ⟨f,good,?_⟩
  intro g hg
  rw [eq]
  exact Nat.le_findGreatest (P:=P) (bound g) ⟨g,hg,rfl⟩

/-- Applies to a globally maximal full-core placement of value m, or to any
valid upper bound m. A positive provisional gain forces a common tight Hall
set for all reachable exits, for *each* choice of m+1 matchable leaves. -/
theorem maximal_cut (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (irr : ∀ i, ¬D i i) (G : Gap H V) (m : ℕ)
    (maximal : ∀ (f : H ↪ V), (∀ i j, D i j → R (f i) (f j)) → rank (board R p s f) ≤ m) :
    ∀ idx : Fin (m+1) ↪ L, (∃ v : Fin (m+1) ↪ V, ∀ j, v j ∈ G.options R p s (idx j)) →
      ∃ J : Finset (Fin (m+1)), (J.biUnion (fun j => G.options R p s (idx j))).card = J.card ∧
        exits D R p G ⊆ J.biUnion (fun j => G.options R p s (idx j)) := by
  apply (all_exits_blocked_iff _ _ _).mp
  intro z hz
  obtain ⟨f,good,eq⟩ := realize_exit D R p s irr G hz
  rw [← eq]; exact maximal f good

/-- No exit can be charged more than once, however long the displacement.
With m+2 distinct exits, any provisional (m+1)-matching permits a gain. -/
theorem many_exits_gain (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (irr : ∀ i, ¬D i i) (G : Gap H V) (m : ℕ) (provisional : m+1 ≤ rank (G.options R p s))
    (many : m+2 ≤ (exits D R p G).card) :
    ∃ f : H ↪ V, (∀ i j, D i j → R (f i) (f j)) ∧
      ∃ idx : Fin (m+1) ↪ L, Extends D R (p ∘ idx) (s ∘ idx) f := by
  classical
  obtain ⟨idx,v,ok⟩ := (matches_iff _ _).mpr provisional
  have escape : ∃ z ∈ exits D R p G, z ∉ univ.map v := by
    by_contra! blocked
    have h := card_le_card (show exits D R p G ⊆ univ.map v from fun _ hz => blocked _ hz)
    simp only [card_map,card_univ,Fintype.card_fin] at h
    omega
  obtain ⟨z,hz,fresh⟩ := escape
  obtain ⟨f,good,eq⟩ := realize_exit D R p s irr G hz
  refine ⟨f,good,(partial_iff D R p s f good _).mp ?_⟩
  rw [eq,retain_iff]
  exact ⟨idx,v,ok,fun j equal => fresh (mem_map.mpr ⟨j,mem_univ _,equal⟩)⟩

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange
