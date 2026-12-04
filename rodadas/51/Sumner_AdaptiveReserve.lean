import Sumner_AdjacentHall

namespace SumnerLocal.ThreeArmBounds.AdaptiveReserve
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable {X : I → Type} [∀ i,Fintype (X i)]

/-- At every stage one may choose a new branch and a new reservation. The
continuation has to work for every possible image of exactly the size used. -/
def Policy (size cost : I → ℕ) (pool : I → Finset V) :
    ℕ → Finset I → Finset V → Prop
  | 0, remaining, _ => remaining=∅
  | k+1, remaining, busy =>
    ∃ i∈remaining, ∃ S : Finset V, S⊆pool i \ busy ∧ cost i≤S.card ∧
      ∀ T⊆S,T.card=size i → Policy size cost pool k (remaining.erase i) (busy∪T)

structure Packing (X : I → Type) (D : ∀ i,X i → X i → Prop) (R : V → V → Prop)
    (pool : I → Finset V) (remaining : Finset I) (busy : Finset V) where
  map : ∀ i∈remaining, X i ↪ V
  locate : ∀ i (hi : i∈remaining) u,map i hi u∈pool i \ busy
  arrows : ∀ i (hi : i∈remaining) u v,D i u v → R (map i hi u) (map i hi v)
  apart : ∀ i j (hi : i∈remaining) (hj : j∈remaining),i≠j → ∀ u v,map i hi u≠map j hj v

theorem pack (D : ∀ i,X i → X i → Prop) (cost : I → ℕ)
    (body : ∀ i, Universal (D i) (cost i)) (R : V → V → Prop) (ht : Tournament R)
    (pool : I → Finset V) (k : ℕ) (remaining : Finset I) (busy : Finset V)
    (plan : Policy (fun i => Fintype.card (X i)) cost pool k remaining busy) :
    Nonempty (Packing X D R pool remaining busy) := by
  classical
  induction k generalizing remaining busy with
  | zero =>
    obtain rfl : remaining=∅ := plan
    exact ⟨⟨fun i hi => False.elim (not_mem_empty i hi), by simp, by simp, by simp⟩⟩
  | succ k ih =>
    obtain ⟨a,ha,S,res,room,next⟩ := plan
    obtain ⟨f,fa⟩ := body a _ (tournament_pull ht
      (Subtype.val_injective : Function.Injective (Subtype.val : (↑S : Type) → V)))
      (by rw [Fintype.card_coe]; exact room)
    let g : X a ↪ V := f.trans (Function.Embedding.subtype _)
    let T := univ.map g
    have used (u) : g u∈T := mem_map.mpr ⟨u,mem_univ _,rfl⟩
    have sub : T⊆S := by
      intro z hz; obtain ⟨u,_,rfl⟩ := mem_map.mp hz; exact (f u).property
    obtain ⟨tail⟩ := ih _ _ (next T sub (by simp [T]))
    let F (i) (hi : i∈remaining) : X i ↪ V :=
      if e : i=a then e.symm ▸ g else tail.map i (mem_erase.mpr ⟨e,hi⟩)
    have onHead (hi : a∈remaining) : F a hi=g := dif_pos rfl
    have off (i) (hi : i∈remaining) (e : i≠a) :
        F i hi=tail.map i (mem_erase.mpr ⟨e,hi⟩) := dif_neg e
    have outside (i) (hi : i∈remaining) (e : i≠a) (v : X i) : F i hi v∉T := by
      rw [off _ hi e]
      exact fun h => (mem_sdiff.mp (tail.locate _ _ v)).2 (mem_union_right _ h)
    refine ⟨⟨F,?_,?_,?_⟩⟩
    · intro i hi u; by_cases e : i=a
      · subst i; rw [onHead ha]; exact res (f u).property
      · rw [off _ hi e]
        obtain ⟨inPool,fresh⟩ := mem_sdiff.mp (tail.locate _ _ u)
        exact mem_sdiff.mpr ⟨inPool,fun hb => fresh (mem_union_left _ hb)⟩
    · intro i hi u v h; by_cases e : i=a
      · subst i; rw [onHead ha]; exact fa u v h
      · rw [off _ hi e]; exact tail.arrows _ _ _ _ h
    · intro i j hi hj different u v
      by_cases ea : i=a
      · subst i; rw [onHead ha]
        intro eq; exact outside j hj different.symm v (eq ▸ used u)
      by_cases eb : j=a
      · subst j; rw [onHead ha]
        intro eq; exact outside i hi different u (eq.symm ▸ used v)
      rw [off i hi ea,off j hj eb]
      exact tail.apart i j _ _ different u v

/-- Two pivot labels together with one disjoint set of labels per branch. -/
abbrev Nodes (X : I → Type) := Bool ⊕ (Σ i,X i)

def Arc (port : I → Adjacent.Port) (D : ∀ i,X i → X i → Prop) :
    Nodes X → Nodes X → Prop
  | .inl i,.inl j => i=false ∧ j=true
  | .inl i,.inr ⟨k,_⟩ => (port k).1=i ∧ (port k).2=true
  | .inr ⟨k,_⟩,.inl j => (port k).1=j ∧ (port k).2=false
  | .inr ⟨i,u⟩,.inr ⟨j,v⟩ => if h : i=j then D j (h ▸ u) v else False

private theorem location {W : Type} [Fintype W] {R : W → W → Prop} (ht : Tournament R) {x y z : W} {p : Adjacent.Port}
    (h : z∈Adjacent.pool R x y p) : z≠x ∧ z≠y ∧
    (if p.2 then R (Adjacent.endpoint x y p.1) z else R z (Adjacent.endpoint x y p.1)) := by
  rcases p with ⟨(_|_),(_|_)⟩
  · obtain ⟨zy,e⟩ := mem_erase.mp h
    have r : R z x := (mem_nb (rev R) _ _).mp e
    exact ⟨((ht _ _).mp r).1,zy,r⟩
  · obtain ⟨zy,e⟩ := mem_erase.mp h
    have r : R x z := (mem_nb R _ _).mp e
    exact ⟨((ht _ _).mp r).1.symm,zy,r⟩
  · obtain ⟨zx,e⟩ := mem_erase.mp h
    have r : R z y := (mem_nb (rev R) _ _).mp e
    exact ⟨zx,((ht _ _).mp r).1,r⟩
  · obtain ⟨zx,e⟩ := mem_erase.mp h
    have r : R y z := (mem_nb R _ _).mp e
    exact ⟨zx,((ht _ _).mp r).1.symm,r⟩

theorem at_pair (port : I → Adjacent.Port) (D : ∀ i,X i → X i → Prop) (cost : I → ℕ)
    (body : ∀ i, Universal (D i) (cost i)) (R : V → V → Prop) (ht : Tournament R)
    (x y : V) (xy : R x y)
    (plan : Policy (fun i => Fintype.card (X i)) cost (fun i => Adjacent.pool R x y (port i))
      (Fintype.card I) univ ∅) :
    ∃ f : Nodes X ↪ V, f (.inl false)=x ∧ f (.inl true)=y ∧
      ∀ u v,Arc port D u v → R (f u) (f v) := by
  classical
  obtain ⟨a⟩ := pack D cost body R ht _ _ _ _ plan
  let g : (Σ i,X i) ↪ V := ⟨fun ⟨i,u⟩ => a.map i (mem_univ _) u,by
    rintro ⟨i,u⟩ ⟨j,v⟩ eq
    by_cases e : i=j
    · subst j; obtain rfl := (a.map i (mem_univ _)).injective eq; rfl
    · exact False.elim (a.apart _ _ (mem_univ _) (mem_univ _) e u v eq)⟩
  have loc (i) (u : X i) := location ht (mem_sdiff.mp (a.locate i (mem_univ _) u)).1
  let endpoints : Bool ↪ V := ⟨Adjacent.endpoint x y,by
    rintro (_|_) (_|_) h <;> first | rfl | exact False.elim (((ht _ _).mp xy).1 h) |
      exact False.elim (((ht _ _).mp xy).1 h.symm)⟩
  let f := combine endpoints g (by
    rintro (_|_) ⟨i,u⟩
    · exact (loc i u).1.symm
    · exact (loc i u).2.1.symm)
  refine ⟨f,rfl,rfl,?_⟩
  rintro (i|⟨i,u⟩) (j|⟨j,v⟩) h
  · obtain ⟨rfl,rfl⟩ := h; exact xy
  · obtain ⟨rfl,hb⟩ := h
    simpa only [hb,if_true,Bool.true_eq] using (loc j v).2.2
  · obtain ⟨rfl,hb⟩ := h
    simpa only [hb,if_false,Bool.false_eq_true] using (loc i u).2.2
  · by_cases e : i=j
    · subst j; exact a.arrows i (mem_univ _) _ _ (by simpa [Arc] using h)
    · simp [Arc,e] at h

end SumnerLocal.ThreeArmBounds.AdaptiveReserve
