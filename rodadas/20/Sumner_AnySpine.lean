import Sumner_AdaptiveBend

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive
open Graft

abbrev Piece := Bool × ℕ

/-- From the hub towards the core, a piece begins with one reversed edge
followed by r+1 edges of the same orientation. -/
noncomputable def blocks (xs : List Piece) (d : Bool) : Shape :=
  List.rec (forkShape d) (fun p _ A => extend (!p.1) (stem A p.1 p.2)) xs

noncomputable def span (xs : List Piece) : ℕ := xs.foldr (fun p n => n+p.2+2) 0

noncomputable def letters (xs : List Piece) : List Bool :=
  xs.foldr (fun p rest => (!p.1) :: (List.replicate (p.2+1) p.1 ++ rest)) []

theorem letters_count (xs : List Piece) : (letters xs).length = span xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change ((!p.1) :: (List.replicate (p.2+1) p.1 ++ letters xs)).length = span xs+p.2+2
    simp [ih]; omega

theorem block_count (xs : List Piece) (d : Bool) : Fintype.card (blocks xs d).Nodes = 7+span xs := by
  induction xs with
  | nil => simp [blocks,forkShape,span]
  | cons p xs ih =>
    change Fintype.card (Bool ⊕ (stem (blocks xs d) p.1 p.2).Nodes) = 7+(span xs+p.2+2)
    rw [Fintype.card_sum,Fintype.card_bool,stem_count,ih]; omega

/-- Every orientation word consists of a terminal uniform run and pieces. -/
theorem cover (word : List Bool) : ∃ l t xs, word = List.replicate l t ++ letters xs := by
  induction word with
  | nil => exact ⟨0,false,[],rfl⟩
  | cons x word ih =>
    obtain ⟨l,t,xs,rfl⟩ := ih
    cases l with
    | zero => exact ⟨1,x,xs,rfl⟩
    | succ k =>
      by_cases eq : x=t
      · subst x; exact ⟨k+2,t,xs,by simp [List.replicate_succ]⟩
      · have rev : x = !t := by cases x <;> cases t <;> simp_all
        exact ⟨0,x,(t,k)::xs,by rw [rev]; rfl⟩

theorem marked_blocks (p : Piece) (xs : List Piece) (d : Bool) :
    Guaranteed (Copy (blocks (p::xs) d)) 2 (2*span (p::xs)+12) := by
  induction xs generalizing p with
  | nil =>
    intro U _ R ht M hm hN
    apply block (labelled_fork d) (by cases d <;> decide) p.1 p.2 U R ht M hm
    change 2*(0+p.2+2)+12 ≤ _ at hN
    cases d <;> simp <;> omega
  | cons q xs ih =>
    intro U _ R ht M hm hN
    apply block (ih q) (by decide) p.1 p.2 U R ht M hm
    change 2*(span (q::xs)+p.2+2)+12 ≤ _ at hN
    omega

noncomputable abbrev spine (l : ℕ) (t : Bool) (xs : List Piece) (d : Bool) : Shape :=
  stem (blocks xs d) t l

theorem vertex_count (a b l : ℕ) (t d : Bool) (xs : List Piece) :
    Fintype.card (HubNodes (spine l t xs d) a b) = a+b+l+span xs+8 := by
  simp [HubNodes,spine,stem_count,block_count]; omega

theorem spine_sumner {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (s t d : Bool) (a b l : ℕ) (xs : List Piece)
    (room : 2*(a+b+l+span xs+8)-2 ≤ Fintype.card V) :
    HubCopy R s (spine l t xs d) a b := by
  cases xs with
  | nil =>
    change 2*(a+b+l+0+8)-2 ≤ _ at room
    apply hub R ht s (rooted_stem (labelled_fork d) (by cases d <;> decide) t l) a b
    · cases d <;> unfold budget <;> split <;> simp_all <;> omega
    · cases d <;> simp <;> omega
  | cons p xs =>
    apply hub R ht s (rooted_stem (marked_blocks p xs d) (by decide) t l) a b
    · unfold budget; split <;> omega
    · omega

/-- Word lists all edges from the neighbour of the hub to the old core root.
The first edge from the hub itself has independent orientation s. -/
theorem arbitrary_word {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (s d : Bool) (a b : ℕ) (word : List Bool)
    (room : 2*(a+b+word.length+8)-2 ≤ Fintype.card V) :
    ∃ l t xs, word = List.replicate l t ++ letters xs ∧ HubCopy R s (spine l t xs d) a b := by
  obtain ⟨l,t,xs,eq⟩ := cover word
  refine ⟨l,t,xs,eq,spine_sumner R ht s t d a b l xs ?_⟩
  simpa [eq,letters_count,Nat.add_assoc] using room

/-- In this orientation the tight short marking from round 19 and the cheaper
host size for the longer marked pattern can be used in different branches. -/
theorem special_bend (r : ℕ) :
    Guaranteed (Copy (extend true (stem (forkShape false) false r))) 2 (2*r+13) := by
  apply two_marks (Run.upper r) (trimmed_guarantee (rooted_stem (labelled_fork false) (by decide) false (r+1)))
  · omega
  · simp; omega
  · simp [budget]; omega

theorem seventeen_in_twentyfour {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (room : 24 ≤ Fintype.card V) :
    HubCopy R true (extend true (stem (forkShape false) false 3)) 4 0 := by
  apply hub R ht true (special_bend 3) 4 0 <;> omega

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive
