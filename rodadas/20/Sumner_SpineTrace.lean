import Sumner_AnySpine

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive
open Finset Graft

/-- Read the orientations directly on distinct host vertices. S records every
used vertex, including the seven vertices of the fork. -/
inductive Route {V : Type} [DecidableEq V] (R : V → V → Prop) (d : Bool) :
    List Bool → V → Finset V → Prop where
  | core (f : (forkShape d).Nodes ↪ V)
      (arcs : ∀ i j, (forkShape d).arc i j → R (f i) (f j)) :
      Route R d [] (f (forkShape d).root) (univ.map f)
  | step {rest x y S} (s : Bool) (edge : orient R s x y) (fresh : x ∉ S)
      (tail : Route R d rest y S) : Route R d (s::rest) x (insert x S)

def Reads (A : Shape) (word : List Bool) (d : Bool) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (R : V → V → Prop) (f : A.Nodes ↪ V),
    (∀ i j, A.arc i j → R (f i) (f j)) →
    ∃ S, Route R d word (f A.root) S ∧ ∀ x ∈ S, ∃ i, f i = x

private theorem reads_core (d : Bool) : Reads (forkShape d) [] d := by
  intro V _ _ R f arc
  exact ⟨_,.core f arc,fun _ hx => by obtain ⟨i,_,eq⟩ := mem_map.mp hx; exact ⟨i,eq⟩⟩

private theorem reads_stem {A : Shape} {word : List Bool} {d : Bool}
    (old : Reads A word d) (e : Bool) (l : ℕ) :
    Reads (stem A e l) (List.replicate l e ++ word) d := by
  induction l with
  | zero => exact old
  | succ k ih =>
    intro V _ _ R f arc
    let u := f (stem A e (k+1)).root
    obtain ⟨g,sep,last,inside⟩ := trim A e k (stem A e (k+1)).root
      (show Copy (stem A e (k+1)) _ (stem A e (k+1)).arc _ from
        ⟨Function.Embedding.refl _,rfl,fun _ _ h => h⟩)
    obtain ⟨S,route,support⟩ := ih V R (g.trans f) (fun i j edge => arc _ _ (inside i j edge))
    refine ⟨insert u S,?_,?_⟩
    · rw [List.replicate_succ,List.cons_append]
      apply Route.step e _ _ route
      · cases e <;> exact arc _ _ last
      · intro hu; obtain ⟨i,eq⟩ := support _ hu; exact sep i (f.injective eq)
    · intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact ⟨_,rfl⟩
      · obtain ⟨i,eq⟩ := support _ hx; exact ⟨g i,eq⟩

private theorem reads_turn {A : Shape} {word : List Bool} {d : Bool}
    (old : Reads A word d) (s : Bool) : Reads (extend s A) (s :: (!s) :: word) d := by
  intro V _ _ R f arc
  let g : A.Nodes ↪ V := ⟨fun i => f (.inr i),fun _ _ h => Sum.inr.inj (f.injective h)⟩
  let w := f (.inl false)
  let v := f (.inl true)
  obtain ⟨S,route,support⟩ := old V R g (fun i j h => arc _ _ (Or.inl ⟨i,j,rfl,rfl,h⟩))
  have disj (b : Bool) : f (.inl b) ∉ S := by
    intro h; obtain ⟨i,eq⟩ := support _ h
    exact Sum.noConfusion (f.injective eq)
  have wv : w ≠ v := fun h => Bool.noConfusion (Sum.inl.inj (f.injective h))
  refine ⟨insert w (insert v S),Route.step s ?_ ?_ (Route.step (!s) ?_ (disj true) route),?_⟩
  · cases s <;> exact arc _ _ (Or.inr ⟨Or.inl rfl,rfl⟩)
  · exact fun h => (mem_insert.mp h).elim wv (disj false)
  · cases s <;> exact arc _ _ (Or.inr ⟨Or.inr rfl,rfl⟩)
  · intro x hx; rcases mem_insert.mp hx with rfl | hx
    · exact ⟨_,rfl⟩
    · rcases mem_insert.mp hx with rfl | hx
      · exact ⟨_,rfl⟩
      · obtain ⟨i,eq⟩ := support _ hx; exact ⟨.inr i,eq⟩

theorem reads_blocks (xs : List Piece) (d : Bool) : Reads (blocks xs d) (letters xs) d := by
  induction xs with
  | nil => exact reads_core d
  | cons p xs ih =>
    have h := reads_turn (reads_stem ih p.1 p.2) (!p.1)
    change Reads _ ((!p.1) :: (List.replicate (p.2+1) p.1 ++ letters xs)) _
    simpa [List.replicate_succ] using h

/-- Statement in terms of host vertices and an arbitrary list of orientations.
No block decomposition occurs in the conclusion. -/
theorem explicit_word {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop)
    (ht : Tournament R) (s d : Bool) (a b : ℕ) (word : List Bool)
    (room : 2*(a+b+word.length+8)-2 ≤ Fintype.card V) :
    ∃ (h u : V) (leaves : (Fin a ⊕ Fin b) ↪ V) (S : Finset V),
      Route R d word u S ∧ h ∉ S ∧
      (∀ i, leaves i ≠ h ∧ leaves i ∉ S) ∧ orient R s h u ∧
      (∀ i, orient R s (leaves (.inl i)) h) ∧ ∀ j, orient R s h (leaves (.inr j)) := by
  obtain ⟨l,t,xs,eq,f,left,right,edge,arc⟩ := arbitrary_word R ht s d a b word room
  let A := spine l t xs d
  let g : A.Nodes ↪ V := ⟨fun i => f (.inr (.inr i)),fun _ _ h => Sum.inr.inj (Sum.inr.inj (f.injective h))⟩
  let leaves : (Fin a ⊕ Fin b) ↪ V := ⟨fun i => f (.inl i),fun _ _ h => Sum.inl.inj (f.injective h)⟩
  obtain ⟨S,route,support⟩ := reads_stem (reads_blocks xs d) t l V R g arc
  refine ⟨_,_,leaves,S,eq ▸ route,?_,?_,edge,left,right⟩
  · intro used; obtain ⟨i,h⟩ := support _ used
    exact Sum.noConfusion (Sum.inr.inj (f.injective h))
  · intro j; constructor
    · intro h; exact Sum.noConfusion (f.injective h)
    · intro used; obtain ⟨i,h⟩ := support _ used; exact Sum.noConfusion (f.injective h)

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive
