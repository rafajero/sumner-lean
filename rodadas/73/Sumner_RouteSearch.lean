import Sumner_DisplacementChains

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites
open Finset MixedBrooms.Attachment.Graft
variable {H L V : Type} [DecidableEq H]

/-- An executable final placement. The swapped-out value is a placeholder at
the next hole and is overwritten when the path is closed. -/
def place (f : H → V) (q : H) : List H → V → H → V
  | [], z, i => if i=q then z else f i
  | w::tail, z, i => place (fun h => if h=q then f w else if h=w then f q else f h) w tail z i

theorem place_eq [Fintype H] [Fintype V] (G : Gap H V) (path : List H) (z : V)
    (hz : z ∈ (travel G path).room) :
    (fun i => (travel G path).close z hz i)=place G.atSite G.hole path z := by
  induction path generalizing G with
  | nil =>
    funext i; by_cases h : i=G.hole
    · subst i; simpa only [place,if_pos rfl] using G.close_here z hz
    · simpa only [place,if_neg h] using G.close_there z hz h
  | cons w tail ih =>
    have swapEq : (fun h => (G.pass w).atSite h) =
        fun h => if h=G.hole then G.atSite w else if h=w then G.atSite G.hole else G.atSite h := by
      funext h; by_cases old : h=G.hole
      · subst h; simp [Gap.pass]
      · by_cases new : h=w
        · subst h; simp [Gap.pass,old]
        · simp only [old,new,if_false]; exact G.pass_kept w old new
    change (fun i => (travel (G.pass w) tail).close z hz i)=_
    rw [ih (G.pass w) hz]
    change place (fun h => (G.pass w).atSite h) w tail z=_
    rw [swapEq]
    rfl

theorem terminal_room [Fintype H] [Fintype V] (G : Gap H V) (path : List H) :
    (travel G path).room=G.room := by
  induction path generalizing G with
  | nil => rfl
  | cons w ws ih => exact (ih (G.pass w)).trans (G.room_pass w)

/-- Build an embedding using only final edge tests on the computable placement.
No adjacency assumption on consecutive moved labels and no intermediate edge tests. -/
theorem place_core [Fintype H] [Fintype V] (D : H → H → Prop) (R : V → V → Prop)
    (p : L → H) (s : L → Bool) (f : H ↪ V) (q : H) (path : List H) (z : V)
    (site : z ∈ free f) (first : ∀ l, p l ≠ q) (safe : ∀ w ∈ path, ∀ l, p l ≠ w)
    (edges : ∀ i j, D i j → R (place f q path z i) (place f q path z j)) :
    ∃ g : H ↪ V, (∀ i, g i=place f q path z i) ∧ (∀ i j, D i j → R (g i) (g j)) ∧
      board R p s g=drop (releaseSite (board R p s f) (f q) (fun l => orient R (s l) (f (p l)) (f q))) z := by
  let T := travel (Gap.mk f q) path
  have room : z ∈ T.room := by
    rw [show T.room=(Gap.mk f q).room from terminal_room _ _]
    exact ((Gap.mk f q).in_room z).mpr (fun i _ => (mem_free f z).mp site i)
  have images := place_eq (Gap.mk f q) path z room
  have atLabel (i : H) : T.close z room i=place f q path z i := congrFun images i
  obtain ⟨last,common⟩ := travel_keeps R p s (Gap.mk f q) path first safe
  refine ⟨T.close z room,atLabel,fun i j ij => ?_,?_⟩
  · rw [atLabel,atLabel]; exact edges i j ij
  · exact (T.close_board R p s last room).trans
      (congrArg (fun t => drop t z) (common.trans (opening R p s f q)))

/-- Filter the finite, repetition-free routes by marked endpoints and by the
actual directed edges in the final placement. Both tests are executable. -/
def winningRoutes [Fintype H] [DecidableEq V] (D : H → H → Prop) [DecidableRel D]
    (R : V → V → Prop) [DecidableRel R] (f : H → V) (q : H)
    (pool : Finset H) (Z : Finset V) (marked : V → Bool) : Finset (List H × V) :=
  ((tails pool.card pool).product Z).filter (fun e => marked e.2=true ∧
    ∀ i j, D i j → R (place f q e.1 e.2 i) (place f q e.1 e.2 j))

theorem search_spec [Fintype H] [DecidableEq V] (D : H → H → Prop) [DecidableRel D]
    (R : V → V → Prop) [DecidableRel R] (f : H → V) (q : H)
    (pool : Finset H) (Z : Finset V) (marked : V → Bool) (path : List H) (z : V) :
    (path,z) ∈ winningRoutes D R f q pool Z marked ↔
      (path.Nodup ∧ ∀ w ∈ path, w ∈ pool) ∧ z ∈ Z ∧ marked z=true ∧
        ∀ i j, D i j → R (place f q path z i) (place f q path z j) := by
  constructor
  · intro h
    obtain ⟨pair,mark,edges⟩ := mem_filter.mp h
    obtain ⟨route,site⟩ := Finset.mem_product.mp pair
    exact ⟨(all_simple_tails _ _).mp route,site,mark,edges⟩
  · rintro ⟨route,site,mark,edges⟩
    exact mem_filter.mpr ⟨Finset.mk_mem_product ((all_simple_tails _ _).mpr route) site,mark,edges⟩

/-- A finite witness for the value of an old board. -/
structure Maximum [Fintype L] (t : L → Finset V) where
  size : ℕ
  leaves : Fin size ↪ L
  sites : Fin size ↪ V
  fits : ∀ j, sites j ∈ t (leaves j)
  best : rank t=size

theorem has_maximum [Fintype L] (t : L → Finset V) : Nonempty (Maximum t) := by
  obtain ⟨a,b,ok⟩ := realizes t
  exact ⟨⟨rank t,a,b,ok,rfl⟩⟩

/-- Test the endpoint after its deletion. oldSize is the original optimum;
the data M are a maximum matching after deleting the endpoint. -/
def flag [Fintype L] [DecidableEq L] [DecidableEq V] (t : L → Finset V) (oldSize : ℕ)
    (M : Maximum t) (allows : L → Bool) : Bool :=
  decide (M.size=oldSize ∧ ∃ l ∈ layer t M.leaves M.sites (Fintype.card L), allows l=true)

theorem flag_iff [Fintype L] [DecidableEq L] [DecidableEq V] (t : L → Finset V) (x z : V)
    (allows : L → Bool) (old : ∀ l, x ∉ t l) (different : x ≠ z) (M : Maximum (drop t z)) :
    flag (drop t z) (rank t) M allows=true ↔ rank t < rank (drop (releaseSite t x (fun l => allows l=true)) z) := by
  simp only [flag,decide_eq_true_eq,mem_last_layer]
  exact (gain_at_exit t x z _ old different M.leaves M.sites M.fits M.best).symm

/-- For every eligible simple route the finite search returns exactly the pairs
that extend the prescribed final placement by one additional labelled leaf. -/
theorem search_exact [Fintype H] [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
    (D : H → H → Prop) [DecidableRel D] (R : V → V → Prop) [DecidableRel R]
    (p : L → H) (s : L → Bool) (f : H ↪ V) (q : H) (pool : Finset H) (Z : Finset V)
    (allowed : L → Bool) (faithful : ∀ l, allowed l=true ↔ orient R (s l) (f (p l)) (f q))
    (M : ∀ z : V, Maximum (drop (board R p s f) z)) (path : List H) (z : V)
    (first : ∀ l, p l ≠ q) (origin_outside : q ∉ pool)
    (safe : ∀ w ∈ pool, ∀ l, p l ≠ w) (fresh : Z ⊆ free f) :
    let t := board R p s f
    let mark := fun y => flag (drop t y) (rank t) (M y) allowed
    (path,z) ∈ winningRoutes D R f q pool Z mark ↔
      (q::path).Nodup ∧ (∀ w ∈ path, w ∈ pool) ∧ z ∈ Z ∧
      ∃ g : H ↪ V, (∀ i, g i=place f q path z i) ∧
        ∃ idx : Fin (rank t+1) ↪ L, Extends D R (p ∘ idx) (s ∘ idx) g := by
  dsimp only
  let t := board R p s f
  have old (l) : f q ∉ t l := fun e => ((mem_free _ _).mp ((mem_candidates _ _ _ _ _).mp e).1 q) rfl
  have pred : (fun l => allowed l=true)=(fun l => orient R (s l) (f (p l)) (f q)) :=
    funext (fun l => propext (faithful l))
  rw [search_spec]
  constructor
  · rintro ⟨⟨simple,inside⟩,hz,marked,edges⟩
    have fr := fresh hz
    obtain ⟨g,images,body,eq⟩ := place_core D R p s f q path z fr first (fun w hw => safe w (inside w hw)) edges
    refine ⟨List.nodup_cons.mpr ⟨fun h => origin_outside (inside q h),simple⟩,inside,hz,g,images,
      (partial_iff D R p s g body _).mp ?_⟩
    have val := (flag_iff t (f q) z allowed old ((mem_free _ _).mp fr q) (M z)).mp marked
    rw [pred] at val
    rw [eq]; exact val
  · rintro ⟨simple,inside,hz,g,images,idx,extension⟩
    have body (i j) (ij : D i j) : R (g i) (g j) := by
      obtain ⟨full,agrees,arcs⟩ := extension
      simpa only [agrees] using arcs (.inl i) (.inl j) ij
    have edges (i j) (ij : D i j) : R (place f q path z i) (place f q path z j) := by
      rw [← images,← images]; exact body i j ij
    have fr := fresh hz
    obtain ⟨g',atSite,_,eq⟩ := place_core D R p s f q path z fr first (fun w hw => safe w (inside w hw)) edges
    have same : g'=g := Function.Embedding.ext (fun i => (atSite i).trans (images i).symm)
    rw [same] at eq
    have val := (partial_iff D R p s g body (rank t+1)).mpr ⟨idx,extension⟩
    rw [eq,← pred] at val
    exact ⟨⟨(List.nodup_cons.mp simple).2,inside⟩,hz,
      (flag_iff t (f q) z allowed old ((mem_free _ _).mp fr q) (M z)).mpr val,edges⟩

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites
