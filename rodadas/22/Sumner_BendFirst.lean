import Sumner_MixedBend

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open Finset Graft

private theorem kept {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop)
    (D : Finset V) (v : {x // x ∈ D}) :
    (nb (fun x y : {z // z ∈ D} => R x.val y.val) v).card = (D ∩ nb R v.val).card := by
  rw [← card_restrict]
  congr 1
  ext z; rw [mem_nb]; simp [restrictMarks,mem_nb]

/-- Choose the bend before the four-leaf hub. All five vertices deleted for
that hub are predecessors of the bend, preserving its entire outgoing pool.
a is the number of hub leaves; the hub has no leaves in the other direction. -/
theorem bend_first {A : Shape} {m N : ℕ} (good : Guaranteed (Copy A) m N)
    {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (a t u : ℕ)
    (inside : (2*a-1)+1 < m+t+a+2)
    (degree : (2*(m+t+a+2)-1)+(2*u-1) < Fintype.card V)
    (room : N+t+u+a+3 ≤ Fintype.card V) : HubCopy R true (shape true A t u) a 0 := by
  classical
  obtain ⟨v,hi,ho⟩ := score R ht (m+t+a+2) u degree
  let P := nb (rev R) v
  change m+t+a+2 ≤ P.card at hi
  obtain ⟨h,hp,hin,hout⟩ := degrees_on R ht P a 1 (inside.trans_le hi)
  obtain ⟨I,isub,ci⟩ := le_card_iff_exists_subset_card.mp hin
  obtain ⟨w,hw⟩ := card_pos.mp hout
  obtain ⟨wp,hwEdge⟩ := mem_filter.mp hw
  have hv : R h v := (mem_nb (rev R) v h).mp hp
  have wv : R w v := (mem_nb (rev R) v w).mp wp
  have leaf {i : V} (ii : i ∈ I) : i ∈ P ∧ R i h := mem_filter.mp (isub ii)
  let E := insert h I
  let D := Eᶜ
  have esub : E ⊆ P := by
    intro z hz; rcases mem_insert.mp hz with rfl|hz
    · exact hp
    · exact (leaf hz).1
  have missing : v ∉ P := fun x => ((ht _ _).mp ((mem_nb (rev R) v v).mp x)).1 rfl
  have vd : v ∈ D := mem_compl.mpr (fun h => missing (esub h))
  have wd : w ∈ D := by
    apply mem_compl.mpr; intro he
    rcases mem_insert.mp he with eq|ii
    · exact ((ht _ _).mp hwEdge).1 eq.symm
    · exact ((ht _ _).mp hwEdge).2 (leaf ii).2
  let vv : {x // x ∈ D} := ⟨v,vd⟩
  let ww : {x // x ∈ D} := ⟨w,wd⟩
  let rel (x y : {z // z ∈ D}) := R x.val y.val
  have ce : E.card ≤ a+1 := by change (insert h I).card ≤ a+1; simpa [ci] using card_insert_le h I
  have rhs : u ≤ (nb rel vv).card := by
    rw [kept R D vv]
    have osub : nb R vv.val ⊆ D := by
      intro z hz; apply mem_compl.mpr; intro hzE
      exact ((ht _ _).mp ((mem_nb R v z).mp hz)).2 ((mem_nb (rev R) v z).mp (esub hzE))
    rw [inter_eq_right.mpr osub]; exact ho
  have lhs : m+t+1 ≤ (nb (rev rel) vv).card := by
    change m+t+1 ≤ (nb (fun x y : {z // z ∈ D} => (rev R) x.val y.val) vv).card
    rw [kept (rev R) D vv]
    change m+t+1 ≤ (D ∩ P).card
    rw [show D ∩ P = P \ E by ext x; simp [D,and_comm],card_sdiff esub]; omega
  have rem : N+t+u+2 ≤ Fintype.card {z // z ∈ D} := by
    rw [Fintype.card_coe,show D = Eᶜ from rfl,card_compl]; omega
  obtain ⟨f,root,arcs⟩ := at_centre good rel (induced ht D) true t u (w := ww) (v := vv) wv lhs rhs rem
  let val : {z // z ∈ D} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let il := (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans ci)).symm
  let ilab : Fin a ↪ V := il.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let empty : Fin 0 ↪ V := ⟨Fin.elim0,fun j => Fin.elim0 j⟩
  let leaves := combine ilab empty (by intro _ j; exact Fin.elim0 j)
  let centre : Unit ↪ V := ⟨fun _ => h,fun _ _ _ => Subsingleton.elim _ _⟩
  have avoid (i) : (f i).val ∉ E := mem_compl.mp (f i).property
  let body := combine centre (f.trans val) (by
    intro _ i eq; change h = (f i).val at eq; exact avoid i (eq ▸ mem_insert_self h I))
  let emb := combine leaves body (by
    intro x y; cases x with
    | inr j => exact Fin.elim0 j
    | inl j =>
      cases y with
      | inl z => exact ((ht _ _).mp (leaf (il j).property).2).1
      | inr i =>
        intro eq; change (il j).val = (f i).val at eq
        exact avoid i (eq ▸ mem_insert_of_mem (il j).property))
  refine ⟨emb,fun i => (leaf (il i).property).2,fun j => Fin.elim0 j,?_,arcs⟩
  change R h (f _).val
  rw [root]; exact hwEdge

theorem all_counts {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t u : ℕ) (outgoing : 1 ≤ u) (room : 2*r+2*t+2*u+19 ≤ Fintype.card V) :
    HubCopy R true (branch r t u) 4 0 := by
  apply bend_first (short_run r) R ht <;> omega

theorem word_order (l : ℕ) (s d : Bool) (xs : List Piece) (t u : ℕ) :
    Fintype.card (HubNodes (shape true (spine l s xs d) t u) 4 0) = l+span xs+t+u+14 := by
  simp [HubNodes,shape,extend,spine,stem_count,block_count]; omega

/-- Independent directions along the path inside the rooted arm. The two
edges w→v←root at the bend are fixed; d selects either base fork. -/
theorem word_family {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (word : List Bool) (d : Bool) (t u : ℕ)
    (room : 2*(word.length+t+u+14)-2 ≤ Fintype.card V) :
    ∃ l s xs, word = List.replicate l s ++ letters xs ∧
      HubCopy R true (shape true (spine l s xs d) t u) 4 0 := by
  obtain ⟨l,s,xs,eq⟩ := cover word
  refine ⟨l,s,xs,eq,?_⟩
  have len : word.length = l+span xs := by simp [eq,letters_count]
  cases xs with
  | nil =>
    change word.length = l+0 at len
    apply bend_first (rooted_stem (labelled_fork d) (by cases d <;> decide) s l) R ht
    all_goals cases d <;> simp [budget] <;> (try split_ifs) <;> omega
  | cons p xs =>
    have good := rooted_stem (marked_blocks p xs d) (by decide) s l
    -- The minimal mark budget can be two, while the four-leaf hub needs nine
    -- available predecessors. One extra candidate covers that endpoint case.
    have larger : Guaranteed (Copy (spine l s (p::xs) d)) (budget l 2+1) (2*span (p::xs)+12+l) := by
      intro U _ rel law M hm hn; exact good U rel law M (by omega) hn
    apply bend_first larger R ht
    · unfold budget; split <;> omega
    · unfold budget; split <;> omega
    · omega

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
