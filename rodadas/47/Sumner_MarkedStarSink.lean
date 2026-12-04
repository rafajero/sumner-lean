import Sumner_StarAnchors
import Mathlib.Data.Fintype.Option

namespace SumnerLocal.ThreeArmBounds.StarPacking
open Finset MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

def Sink {X : Type} (D : X → X → Prop) (mark : X → Prop) : Option X → Option X → Prop
  | some i, some j => D i j
  | some i, none => mark i
  | _, _ => False

def Mark {U : Type} {k : ℕ} (earlier : U → Prop) (last : Option (Fin k)) :
    U ⊕ Option (Fin k) → Prop
  | .inl i => earlier i
  | .inr j => j=last

abbrev Tree {U : Type} (D : U → U → Prop) (earlier : U → Prop)
    (k : ℕ) (b : Bool) (j : Option (Fin k)) := Sink (ForestBudget.Split D (Arc k b)) (Mark earlier j)

private noncomputable def addPoint {Y V : Type} (x : V) (f : Y ↪ V) (fresh : ∀ y,f y≠x) : Option Y ↪ V where
  toFun := fun i => i.elim x f
  inj' := by
    rintro (_|i) (_|j) h
    · rfl
    · exact False.elim (fresh j h.symm)
    · exact False.elim (fresh i h)
    · exact congrArg some (f.injective h)

private theorem add_sink {X V : Type} {D : X → X → Prop} {R : V → V → Prop} {m : X → Prop}
    (x : V) (f : X ↪ V) (fresh : ∀ i,f i≠x) (edges : ∀ i j,D i j → R (f i) (f j))
    (marks : ∀ i,m i → R (f i) x) : Embeds (Sink D m) R := by
  refine ⟨addPoint x f fresh,?_⟩
  rintro (_|i) (_|j) h
  · exact h.elim
  · exact h.elim
  · exact marks i h
  · exact edges i j h

/-- Give the prescribed leaf its reserved image by a transposition inside
the available pool. Other labels stay injective. -/
private theorem marked_labels {V : Type} (W : Finset V) {k : ℕ} (j : Option (Fin k))
    (a : V) (room : k≤W.card) (ha : j.isSome=true → a∈W) :
    ∃ f : Fin k ↪ V, (∀ i,f i∈W) ∧ ∀ i,j=some i → f i=a := by
  classical
  obtain ⟨L,sub,cL⟩ := le_card_iff_exists_subset_card.mp room
  let f := labels L cL
  have mem (i) : f i∈W := sub (labels_mem L cL i)
  cases j with
  | none => exact ⟨f,mem,by simp⟩
  | some j =>
    let g := f.trans (Equiv.swap (f j) a).toEmbedding
    refine ⟨g,?_,?_⟩
    · intro i
      change Equiv.swap (f j) a (f i)∈W
      by_cases eq : f i=f j
      · rw [eq,Equiv.swap_apply_left]; exact ha rfl
      by_cases ea : f i=a
      · rw [ea,Equiv.swap_apply_right]; exact mem j
      rw [Equiv.swap_apply_of_ne_of_ne eq ea]; exact mem i
    · rintro i eq
      have same := Option.some.inj eq
      subst i
      exact Equiv.swap_apply_left _ _

/-- Attach the last star to a reserved sink. Earlier vertices may have
arbitrary internal edges and any number of attachment marks. -/
private theorem from_anchor {U V : Type} [Fintype U] [Fintype V]
    (D : U → U → Prop) (m : U → Prop) (k : ℕ) (b : Bool) (j : Option (Fin k))
    (forest : Universal D (Fintype.card U+1)) (k2 : 2≤k)
    (R : V → V → Prop) (ht : Tournament R) {x c a : V}
    (plan : Anchor R (Fintype.card U+k+1) b j.isSome x c a) :
    Embeds (Tree D m k b j) R := by
  classical
  let I := ((nb (rev R) x).erase c).erase a
  have room : Fintype.card U+1≤I.card := by
    have one := pred_card_le_card_erase (s:=nb (rev R) x) (a:=c)
    have two := pred_card_le_card_erase (s:=(nb (rev R) x).erase c) (a:=a)
    have d := plan.predecessors
    dsimp [I]; omega
  obtain ⟨h,edges⟩ := forest _ (tournament_pull ht
    (Subtype.val_injective : Function.Injective (Subtype.val : (↑I : Type) → V)))
    (by rw [Fintype.card_coe]; exact room)
  let f := h.trans (Function.Embedding.subtype _)
  have whereF (u) : f u≠a ∧ f u≠c ∧ R (f u) x := by
    obtain ⟨ha,hi⟩ := mem_erase.mp (h u).property
    obtain ⟨hc,hi⟩ := mem_erase.mp hi
    exact ⟨ha,hc,(mem_nb (rev R) _ _).mp hi⟩
  let used := univ.map f
  have usedF (u) : f u∈used := mem_map.mpr ⟨u,mem_univ _,rfl⟩
  let pool := ((nb (orient R b) c).erase x) \ used
  have enough : k≤pool.card := by
    have d := plan.leaves
    have sz : used.card=Fintype.card U := by simp [used]
    have gap := le_card_sdiff used ((nb (orient R b) c).erase x)
    dsimp [pool]; omega
  obtain ⟨leaves,fit,pin⟩ := marked_labels pool j a enough (by
    intro active
    obtain ⟨ca,ax⟩ := plan.leafMark active
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨((ht _ _).mp ax).1,(mem_nb _ _ _).mpr ca⟩,?_⟩
    rintro hu
    obtain ⟨i,_,hi⟩ := mem_map.mp hu
    exact (whereF i).1 hi)
  have leafInfo (i) : leaves i≠x ∧ orient R b c (leaves i) ∧ leaves i∉used := by
    obtain ⟨inside,free⟩ := mem_sdiff.mp (fit i)
    obtain ⟨away,win⟩ := mem_erase.mp inside
    exact ⟨away,(mem_nb _ _ _).mp win,free⟩
  let g := addPoint c leaves (fun i => ((orient_law ht b _ _).mp (leafInfo i).2.1).1.symm)
  have star (i l) (il : Arc k b i l) : R (g i) (g l) := by
    rcases i with _|i <;> rcases l with _|l
    · exact il.elim
    · cases il; exact (leafInfo l).2.1
    · cases il; exact (leafInfo i).2.1
    · exact il.elim
  have marked : R (g j) x := by
    cases j with
    | none => exact plan.centerMark rfl
    | some i =>
      change R (leaves i) x
      rw [pin i rfl]; exact (plan.leafMark rfl).2
  let both := combine f g (by
    rintro u (_|i)
    · exact (whereF u).2.1
    · intro same; exact (leafInfo i).2.2 (same ▸ usedF u))
  apply add_sink x both
  · rintro (u|_|i)
    · exact ((ht _ _).mp (whereF u).2.2).1
    · exact plan.different
    · exact (leafInfo i).1
  · rintro (u|u) (v|v) uv
    · exact edges _ _ uv
    · exact uv.elim
    · exact uv.elim
    · exact star _ _ uv
  · rintro (u|v) hv
    · exact (whereF u).2.2
    · change v=j at hv
      subst v; exact marked

/-- General marked-star extension. At least two leaves on the last star
and enough total room for embedding it first in the extra-degree case. -/
theorem marked_star_sink {U : Type} [Fintype U] (D : U → U → Prop) (m : U → Prop)
    (k : ℕ) (b : Bool) (j : Option (Fin k)) (forest : Universal D (Fintype.card U+1))
    (k2 : 2≤k) (fits : k≤Fintype.card U+2) :
    Universal (Tree D m k b j) (2*(Fintype.card U+k+1)) := by
  classical
  let t := Fintype.card U+k+1
  apply Pivot.of_exact
  intro R ht
  have sz := Fintype.card_fin (2*t)
  rcases anchors R ht t (by dsimp [t]; omega) sz b j.isSome with ⟨x,dx⟩|⟨x,c,a,h⟩
  · let I := nb (rev R) x
    have large : Fintype.card U+k+1+1≤Fintype.card (↑I : Type) := by rw [Fintype.card_coe]; exact dx
    have bound := @ForestBudget.pack (Option (Fin k)) U _ (Arc k b) D (max 1 (2*k)) (Fintype.card U+1)
      (by exact @star_bound k b) (by exact @forest)
    obtain ⟨g,edges⟩ := bound (fun u v : (↑I : Type) => R u.val v.val) (tournament_pull ht Subtype.val_injective) (by
      simp only [Fintype.card_option,Fintype.card_fin]; omega)
    let f := (Equiv.sumComm U (Option (Fin k))).toEmbedding.trans (g.trans (Function.Embedding.subtype _))
    have into (i) : R (f i) x := (mem_nb (rev R) _ _).mp (g i.swap).property
    apply add_sink x f (fun i => ((ht _ _).mp (into i)).1)
    · rintro (i|i) (l|l) il
      · exact edges (.inr i) (.inr l) il
      · exact il.elim
      · exact il.elim
      · exact edges (.inl i) (.inl l) il
    · exact fun i _ => into i
  · exact from_anchor D m k b j (by exact @forest) k2 R ht h

end SumnerLocal.ThreeArmBounds.StarPacking
