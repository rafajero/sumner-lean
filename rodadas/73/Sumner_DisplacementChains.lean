import Sumner_PathSlide
import Sumner_AlternatingSearch

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites
open Finset MixedBrooms.Attachment.Graft
open scoped Classical
variable {H L V : Type} [Fintype H] [Fintype V]

/-- Open at the specified occupant, with all parent images still fixed. -/
theorem opening (R : V → V → Prop) (p : L → H) (s : L → Bool) (f : H ↪ V) (q : H) :
    (Gap.mk f q).options R p s =
      releaseSite (board R p s f) (f q) (fun l => orient R (s l) (f (p l)) (f q)) := by
  classical
  funext l; ext v
  rw [Gap.options,mem_candidates,Gap.in_room,mem_releaseSite,board,mem_candidates,mem_free]
  constructor
  · rintro ⟨room,edge⟩
    by_cases hx : v=f q
    · exact Or.inr ⟨hx,hx ▸ edge⟩
    · exact Or.inl ⟨fun j => by by_cases h : j=q; exact h ▸ Ne.symm hx; exact room j h,edge⟩
  · rintro (⟨free,edge⟩ | ⟨rfl,edge⟩)
    · exact ⟨fun j _ => free j,edge⟩
    · exact ⟨fun j ne eq => ne (f.injective eq),edge⟩

/-- Pass the vacancy successively, performing the displacements simultaneously.
Only the resulting occupied edges are tested, so intermediate partial placements
may violate an edge that will later move. -/
noncomputable def travel : Gap H V → List H → Gap H V
  | G, [] => G
  | G, w::rest => travel (G.pass w) rest

theorem travel_keeps (R : V → V → Prop) (p : L → H) (s : L → Bool) (G : Gap H V)
    (path : List H) (initial : ∀ l, p l ≠ G.hole) (safe : ∀ w ∈ path, ∀ l, p l ≠ w) :
    (∀ l, p l ≠ (travel G path).hole) ∧ (travel G path).options R p s=G.options R p s := by
  induction path generalizing G with
  | nil => exact ⟨initial,rfl⟩
  | cons w ws ih =>
    have next := safe w (List.mem_cons_self _ _)
    obtain ⟨last,unchanged⟩ := ih (G.pass w) next (fun v hv => safe v (List.mem_cons_of_mem _ hv))
    exact ⟨last,unchanged.trans (G.options_pass R p s w initial next)⟩

/-- Soundness of the explicit displacement sequence, without any assumption
about the partial placements before its final step. -/
theorem construct (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (f : H ↪ V) (q : H) (path : List H) (z : V)
    (irr : ∀ j, ¬ D j j) (first : ∀ l, p l ≠ q) (safe : ∀ w ∈ path, ∀ l, p l ≠ w)
    (sound : (travel ⟨f,q⟩ path).Sound D R) (endAt : (travel ⟨f,q⟩ path).CanClose D R z) :
    let g := (travel ⟨f,q⟩ path).close z endAt.1
    (∀ i j, D i j → R (g i) (g j)) ∧ board R p s g =
      drop (releaseSite (board R p s f) (f q) (fun l => orient R (s l) (f (p l)) (f q))) z := by
  let T := travel (Gap.mk f q) path
  obtain ⟨last,common⟩ := travel_keeps R p s (Gap.mk f q) path first safe
  refine ⟨T.close_edges D R irr sound endAt,?_⟩
  exact (T.close_board R p s last endAt.1).trans (congrArg (fun t => drop t z)
    (common.trans (opening R p s f q)))

/-- Enumerate every ordered simple tail from a finite pool of permitted labels. -/
def tails [DecidableEq H] : ℕ → Finset H → Finset (List H)
  | 0, _ => {[]}
  | n+1, P => insert [] (P.biUnion (fun w => (tails n (P.erase w)).image (List.cons w)))

theorem mem_tails [DecidableEq H] (n : ℕ) (P : Finset H) (path : List H) :
    path ∈ tails n P ↔ path.Nodup ∧ (∀ w ∈ path, w ∈ P) ∧ path.length ≤ n := by
  classical
  induction n generalizing P path with
  | zero => cases path <;> simp [tails]
  | succ n ih =>
    cases path with
    | nil => simp [tails]
    | cons w ws =>
      simp only [tails,mem_insert,List.cons_ne_nil,false_or,mem_biUnion,mem_image]
      constructor
      · rintro ⟨u,hu,rest,hr,h⟩
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        obtain ⟨distinct,inside,small⟩ := (ih _ _).mp hr
        refine ⟨List.nodup_cons.mpr ⟨fun hw => (mem_erase.mp (inside _ hw)).1 rfl,distinct⟩,?_,?_⟩
        · intro v hv; rcases List.mem_cons.mp hv with h | old
          · exact h ▸ hu
          · exact (mem_erase.mp (inside v old)).2
        · simpa using small
      · rintro ⟨simple,inside,len⟩
        obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp simple
        exact ⟨w,inside _ (List.mem_cons_self _ _),ws,(ih _ _).mpr ⟨distinct,
          fun v hv => mem_erase.mpr ⟨fun eq => fresh (eq ▸ hv),inside v (List.mem_cons_of_mem _ hv)⟩,
          by simpa using len⟩,rfl⟩

theorem all_simple_tails [DecidableEq H] (P : Finset H) (path : List H) :
    path ∈ tails P.card P ↔ path.Nodup ∧ ∀ w ∈ path, w ∈ P := by
  rw [mem_tails]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · rintro ⟨distinct,inside⟩
    have sub : path.toFinset ⊆ P := fun w hw => inside w (List.mem_toFinset.mp hw)
    have h := card_le_card sub
    rw [List.toFinset_card_of_nodup distinct] at h
    exact ⟨distinct,inside,h⟩

/-- End-to-end criterion for an actual labelled extension after this specific
route. The alternating layer uses a maximum matching on the old board minus z. -/
theorem route_gain [Fintype L] [DecidableEq L] [DecidableEq V]
    (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (f : H ↪ V) (q : H) (path : List H) (z : V) (different : f q ≠ z)
    (irr : ∀ j, ¬D j j) (first : ∀ l, p l ≠ q) (safe : ∀ w ∈ path, ∀ l, p l ≠ w)
    (sound : (travel ⟨f,q⟩ path).Sound D R) (endAt : (travel ⟨f,q⟩ path).CanClose D R z)
    {k : ℕ} (a : Fin k ↪ L) (b : Fin k ↪ V)
    (ok : ∀ j, b j ∈ drop (board R p s f) z (a j)) (best : rank (drop (board R p s f) z)=k) :
    let t := board R p s f
    let g := (travel ⟨f,q⟩ path).close z endAt.1
    (∃ idx : Fin (rank t+1) ↪ L, Extends D R (p ∘ idx) (s ∘ idx) g) ↔
      k=rank t ∧ ∃ l ∈ layer (drop t z) a b (Fintype.card L), orient R (s l) (f (p l)) (f q) := by
  obtain ⟨edges,eq⟩ := construct D R p s f q path z irr first safe sound endAt
  dsimp only
  rw [← partial_iff D R p s _ edges,eq]
  have closed (l) : f q ∉ board R p s f l := fun e =>
    ((mem_free _ _).mp ((mem_candidates _ _ _ _ _).mp e).1 q) rfl
  simpa only [mem_last_layer] using gain_at_exit (board R p s f) (f q) z
    (fun l => orient R (s l) (f (p l)) (f q)) closed different a b ok best

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites
