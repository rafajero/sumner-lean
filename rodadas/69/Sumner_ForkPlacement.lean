import Sumner_RootSlack
import Sumner_LabelledStars

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkSavings
open Finset MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

/-- The normalized small branch has centre 0 and two equally directed tips. -/
def Tips (s : Bool) (i j : Fin 3) : Prop :=
  if s then i=0 ∧ j≠0 else j=0 ∧ i≠0

def Attach {X : Type} (D : X → X → Prop) (p : X) (s : Bool) : X ⊕ Fin 3 → X ⊕ Fin 3 → Prop
  | .inl u, .inl v => D u v
  | .inr i, .inl u => i=0 ∧ u=p
  | .inl _, .inr _ => False
  | .inr i, .inr j => Tips s i j

abbrev Tree {W : Type} (F : W → W → Prop) (x : W) (t : ℕ) (s : Bool) :=
  Attach (PendantPivot.Forward F {x} t) (.inl none) s

instance (s : Bool) : DecidableRel (Tips s) := by intro i j; unfold Tips; infer_instance
instance {X : Type} [DecidableEq X] (D : X → X → Prop) [DecidableRel D] (p : X) (s : Bool) :
    DecidableRel (Attach D p s) := by rintro (u|u) (v|v) <;> unfold Attach <;> infer_instance

structure Placed {V : Type} (R : V → V → Prop) (s : Bool) (p : V) where
  labels : Fin 3 ↪ V
  apart : ∀ i, labels i ≠ p
  bridge : R (labels 0) p
  arcs : ∀ i j, Tips s i j → R (labels i) (labels j)

private theorem in_pool {W V : Type} [Fintype V] {F : W → W → Prop} {B : ℕ}
    (cert : Universal F B) (R : V → V → Prop) (ht : Tournament R) (S : Finset V)
    (size : B ≤ S.card) :
    ∃ g : W ↪ V, (∀ u v, F u v → R (g u) (g v)) ∧ ∀ u, g u ∈ S := by
  obtain ⟨f,arcs⟩ := cert _ (induced ht S) (by rwa [Fintype.card_coe])
  exact ⟨f.trans (Function.Embedding.subtype _),arcs,fun u => (f u).property⟩

private theorem three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have all : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  exact all i

/-- Four vertices suffice for either fork. Use the two-leaf star theorem. -/
private theorem inside {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (S : Finset V) (s : Bool) (size : 4 ≤ S.card) :
    ∃ g : Fin 3 ↪ V, (∀ i j, Tips s i j → R (g i) (g j)) ∧ ∀ i, g i ∈ S := by
  let i : Fin 3 ↪ Option (Fin 2) := ⟨[none,some 0,some 1].get,by decide⟩
  obtain ⟨g,arcs,located⟩ := in_pool (StarPacking.star_bound 2 s) R ht S (by simpa using size)
  refine ⟨i.trans g,?_,fun j => located (i j)⟩
  intro u v e
  apply arcs
  rcases three u with rfl|rfl|rfl <;> rcases three v with rfl|rfl|rfl <;>
    cases s <;> first | rfl | exact False.elim (by revert e; decide)

theorem in_predecessors {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (s : Bool) (p : V) (S : Finset V) (sub : S ⊆ nb (rev R) p) (size : 4 ≤ S.card) :
    ∃ A : Placed R s p, ∀ i, A.labels i ∈ S := by
  obtain ⟨g,arcs,located⟩ := inside R ht S s size
  have past (i) : R (g i) p := (mem_nb (rev R) _ _).mp (sub (located i))
  exact ⟨⟨g,fun i => ((ht _ _).mp (past i)).1,past 0,arcs⟩,located⟩

/-- Five low-indegree vertices suffice to choose a pivot for either sign.
For the outward sign only one tip and the pivot must be in the subset. -/
theorem choose_low {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (s : Bool) (L : Finset V) (large : 5 ≤ L.card)
    (outroom : ∀ c ∈ L, 3 ≤ (nb R c).card) :
    ∃ p ∈ L, Nonempty (Placed R s p) := by
  classical
  have build (c p u v : V) (hp : p ∈ L) (cp : R c p) (cu : orient R s c u) (cv : orient R s c v)
      (up : u ≠ p) (vp : v ≠ p) (uv : u ≠ v) : ∃ p ∈ L, Nonempty (Placed R s p) := by
    let g : Fin 3 ↪ V := ⟨[c,u,v].get,List.nodup_iff_injective_get.mp (by
      simp [List.nodup_cons,((orient_law ht s _ _).mp cu).1,((orient_law ht s _ _).mp cv).1,uv])⟩
    refine ⟨p,hp,⟨⟨g,?_,cp,?_⟩⟩⟩
    · intro i; rcases three i with rfl|rfl|rfl
      exacts [((ht _ _).mp cp).1,up,vp]
    · intro i j e
      rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl <;>
        cases s <;> first | exact cu | exact cv | exact False.elim (by revert e; decide)
  cases s
  · obtain ⟨c,_,hi,ho⟩ := Attachment.degrees_on R ht L 2 1 (by omega)
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp hi
    obtain ⟨p,hp⟩ := card_pos.mp ho
    have pu := (mem_filter.mp hu).2
    have pv := (mem_filter.mp hv).2
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    exact build c p u v hp cp pu pv (fun e => ((ht _ _).mp cp).2 (e ▸ pu))
      (fun e => ((ht _ _).mp cp).2 (e ▸ pv)) uv
  · obtain ⟨c,hc,_,ho⟩ := Attachment.degrees_on R ht L 0 2 (by omega)
    obtain ⟨p,hp,u,hu,pu⟩ := one_lt_card.mp ho
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    have cu := (mem_filter.mp hu).2
    let O := nb R c
    have op : p ∈ O := (mem_nb R _ _).mpr cp
    have ou : u ∈ O.erase p := mem_erase.mpr ⟨pu.symm,(mem_nb R _ _).mpr cu⟩
    obtain ⟨v,hv⟩ := card_pos.mp (show 0<((O.erase p).erase u).card by
      rw [card_erase_of_mem ou,card_erase_of_mem op]
      have := outroom c hc
      change 3≤O.card at this
      omega)
    obtain ⟨vu,hv⟩ := mem_erase.mp hv
    obtain ⟨vp,hv⟩ := mem_erase.mp hv
    exact build c p u v hp cp cu ((mem_nb R _ _).mp hv) pu.symm vp vu.symm

private theorem join {W V : Type} [Fintype V] {R : V → V → Prop} {F : W → W → Prop}
    {x : W} {t : ℕ} {s : Bool} {p : V} (g : Placed R s p) (f : Option W ⊕ Fin t ↪ V)
    (arcs : ∀ i j, PendantPivot.Forward F {x} t i j → R (f i) (f j))
    (pivot : f (.inl none) = p) (sep : ∀ i j, f i ≠ g.labels j) : Embeds (Tree F x t s) R := by
  refine ⟨combine f g.labels sep,?_⟩
  rintro (i|i) (j|j) e
  · exact arcs _ _ e
  · exact e.elim
  · obtain ⟨rfl,rfl⟩ := e
    change R (g.labels 0) (f (.inl none))
    rw [pivot]
    exact g.bridge
  · exact g.arcs _ _ e

/-- Complete the forward leaves after the large branch and the small fork are placed. -/
private theorem finish {W V : Type} [Fintype W] [Fintype V]
    {R : V → V → Prop} (ht : Tournament R) {F : W → W → Prop} {x : W} {t : ℕ}
    {s : Bool} {p : V} (g : Placed R s p) (f : W ↪ V)
    (arcs : ∀ i j, F i j → R (f i) (f j)) (pSep : ∀ w, p ≠ f w)
    (bridge : R p (f x)) (apart : ∀ w j, f w ≠ g.labels j)
    (O : Finset V) (out : ∀ v ∈ O, R p v) (extra : ∀ j, g.labels j ∉ O)
    (room : t ≤ (O \ univ.map f).card) : Embeds (Tree F x t s) R := by
  classical
  obtain ⟨S,sub,cs⟩ := le_card_iff_exists_subset_card.mp room
  let l := labels S cs
  have free (j) := mem_sdiff.mp (sub (labels_mem S cs j))
  have toLeaf (j) := out _ (free j).1
  let old : Option W ↪ V := ⟨fun w => w.elim p f,by
    rintro (_|a) (_|b) h
    · rfl
    · exact (pSep _ h).elim
    · exact (pSep _ h.symm).elim
    · exact congrArg some (f.injective h)⟩
  let full := combine old l (by
    rintro (_|w) j h
    · exact ((ht _ _).mp (toLeaf j)).1 h
    · exact (free j).2 (mem_map.mpr ⟨w,mem_univ _,h⟩))
  refine join g full ?_ rfl ?_
  · rintro ((_ | u) | i) ((_ | v) | j) edge
    all_goals simp [PendantPivot.Forward,LeafTransfer.Add,PendantPivot.Trunk] at edge
    · subst v; exact bridge
    · exact toLeaf j
    · exact arcs _ _ edge
  · rintro ((_ | w) | i) j h
    · exact g.apart j h.symm
    · exact apart w j h
    · exact extra j (h ▸ (free i).1)

theorem full_branch {W V : Type} [Fintype W] [Fintype V]
    {F : W → W → Prop} {x : W} {B t : ℕ} (forest : Universal F B)
    (R : V → V → Prop) (ht : Tournament R) {p : V} {s : Bool} (g : Placed R s p)
    (O : Finset V) (out : ∀ v ∈ O, R p v) (extra : ∀ j, g.labels j ∉ O)
    (branch : B ≤ O.card) (total : Fintype.card W+t ≤ O.card) : Embeds (Tree F x t s) R := by
  classical
  obtain ⟨f,arcs,loc⟩ := in_pool forest R ht O branch
  exact finish ht g f arcs (fun w => ((ht _ _).mp (out _ (loc w))).1) (out _ (loc x))
    (fun w j e => extra j (e ▸ loc w)) O out extra (by
      have d := le_card_sdiff (univ.map f) O
      rw [card_map,card_univ] at d
      omega)

/-- A known non-root source can be placed in a predecessor of the pivot.
Only the other branch vertices consume outgoing slots. -/
theorem with_source {W V : Type} [Fintype W] [DecidableEq W] [Fintype V]
    {F : W → W → Prop} {x w : W} (nx : x ≠ w) (source : ∀ u, ¬ F u w)
    {C t : ℕ} (cut : Universal (RootSlack.Without F w) C)
    (R : V → V → Prop) (ht : Tournament R) {p y : V} (yp : R y p)
    (s : Bool) (inroom : 4 ≤ ((nb (rev R) p).erase y).card)
    (outroom : Fintype.card W+t-1 ≤ (nb R p).card) (Q : Finset V)
    (fromP : ∀ v ∈ Q, R p v) (fromY : ∀ v ∈ Q, R y v) (room : C ≤ Q.card) :
    Embeds (Tree F x t s) R := by
  classical
  obtain ⟨g,loc⟩ := in_predecessors R ht s p ((nb (rev R) p).erase y) (erase_subset _ _) inroom
  obtain ⟨e,ea,el⟩ := in_pool cut R ht Q room
  have intoP i : R (g.labels i) p := (mem_nb (rev R) _ _).mp (mem_erase.mp (loc i)).2
  have pe u := fromP _ (el u)
  have notY (u) : e u ≠ y := fun h => ((ht _ _).mp yp).2 (h ▸ pe u)
  let f : W ↪ V := ⟨fun u => if hu : u ≠ w then e ⟨u,hu⟩ else y,by
    intro u v uv
    by_cases hu : u ≠ w <;> by_cases hv : v ≠ w
    · simp only [dif_pos hu,dif_pos hv] at uv
      exact congrArg Subtype.val (e.injective uv)
    · simp only [dif_pos hu,dif_neg hv] at uv
      exact (notY _ uv).elim
    · simp only [dif_neg hu,dif_pos hv] at uv
      exact (notY _ uv.symm).elim
    · exact (not_ne_iff.mp hu).trans (not_ne_iff.mp hv).symm⟩
  have self : f w = y := dif_neg (fun nw => nw rfl)
  have rest (i : W) (hi : i ≠ w) : f i = e ⟨i,hi⟩ := dif_pos hi
  have arcs i j (a : F i j) : R (f i) (f j) := by
    have hj : j ≠ w := fun eq => source i (eq ▸ a)
    rw [rest j hj]
    by_cases hi : i ≠ w
    · rw [rest i hi]; exact ea _ _ a
    · rw [not_ne_iff.mp hi,self]; exact fromY _ (el _)
  have dp i : p ≠ f i := by
    by_cases hi : i ≠ w
    · rw [rest i hi]; exact ((ht _ _).mp (pe _)).1
    · rw [not_ne_iff.mp hi,self]; exact ((ht _ _).mp yp).1.symm
  have disj i j : f i ≠ g.labels j := by
    by_cases hi : i ≠ w
    · rw [rest i hi]
      intro h; exact ((ht _ _).mp (intoP j)).2 (h ▸ pe ⟨i,hi⟩)
    · rw [not_ne_iff.mp hi,self]
      exact (mem_erase.mp (loc j)).1.symm
  apply finish ht g f arcs dp (by rw [rest x nx]; exact pe _) disj (nb R p)
    (fun v hv => (mem_nb R _ _).mp hv) (fun j h => ((ht _ _).mp (intoP j)).2 ((mem_nb R _ _).mp h))
  have used : univ.map f = insert y (univ.map e) := by
    ext z
    simp only [mem_insert,mem_map,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      by_cases hi : i ≠ w
      · exact Or.inr ⟨⟨i,hi⟩,(rest i hi).symm⟩
      · exact Or.inl (by rw [not_ne_iff.mp hi,self])
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨w,self⟩
      · exact ⟨i.val,rest i.val i.property⟩
  rw [used,sdiff_insert_of_not_mem (fun h => ((ht _ _).mp yp).2 ((mem_nb R _ _).mp h))]
  have count : (univ.map e).card = Fintype.card W-1 := by
    rw [card_map,card_univ,Fintype.card_subtype_compl]
    simp
  have d := le_card_sdiff (univ.map e) (nb R p)
  rw [count] at d
  have positive : 0<Fintype.card W := Fintype.card_pos_iff.mpr ⟨x⟩
  omega

end SumnerLocal.ThreeArmBounds.Pivot.ForkSavings
