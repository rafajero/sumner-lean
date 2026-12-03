import Sumner_LeafyExamples

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open Finset Graft

noncomputable abbrev nb {V : Type} [Fintype V] (R : V → V → Prop) (x : V) := LeafSlots.nb R x
abbrev rev {V : Type} (R : V → V → Prop) := fun x y => R y x

theorem mem_nb {V : Type} [Fintype V] (R : V → V → Prop) (x y : V) :
    y ∈ nb R x ↔ R x y := by classical simp [nb,LeafSlots.nb]

theorem induced {V : Type} {R : V → V → Prop} (ht : Tournament R) (D : Finset V) :
    Tournament (fun x y : {z // z ∈ D} => R x.val y.val) := by
  intro x y; change R x.val y.val ↔ x ≠ y ∧ ¬ R y.val x.val; rw [ht]; exact and_congr_left (fun _ => not_congr Subtype.ext_iff.symm)

noncomputable def restrictMarks {V : Type} [DecidableEq V] (D M : Finset V) : Finset {z // z ∈ D} :=
  D.attach.filter (fun x => x.val ∈ M)

theorem card_restrict {V : Type} [DecidableEq V] (D M : Finset V) :
    (restrictMarks D M).card = (D ∩ M).card := by
  let inc : {z // z ∈ D} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : (restrictMarks D M).map inc = D ∩ M := by
    ext z; constructor
    · intro hz; obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
      exact mem_inter.mpr ⟨x.property,(mem_filter.mp hx).2⟩
    · intro hz; obtain ⟨hd,hm⟩ := mem_inter.mp hz
      exact mem_map.mpr ⟨⟨z,hd⟩,mem_filter.mpr ⟨mem_attach _ _,hm⟩,rfl⟩
  rw [← eq,card_map]

/-- Removing the low-outdegree heads costs at most 2u−1 vertices and marks.
Indegree in the remaining tournament gives a lower bound in the original one. -/
theorem two_sided {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (M : Finset V) {n s k : ℕ} (u : ℕ) (pos : 0 < k) (test : ScoreTest n s k)
    (marks : s+(2*u-1) ≤ M.card) (room : n+(2*u-1) ≤ Fintype.card V) :
    ∃ w ∈ M, ∃ v, R w v ∧ k ≤ (nb (rev R) v).card ∧ u ≤ (nb R v).card := by
  classical
  let B := univ.filter (fun x => (nb R x).card < u)
  have low := low_bound R ht B u (fun _ h => (mem_filter.mp h).2)
  let D := Bᶜ
  have dc : n ≤ D.card := by change n ≤ Bᶜ.card; rw [card_compl]; omega
  have mc : s ≤ (restrictMarks D M).card := by
    rw [card_restrict,show D ∩ M = M \ B by ext x; simp [D,and_comm]]
    have := card_sdiff_add_card_inter M B
    have := card_le_card (inter_subset_right M B); omega
  let rel (x y : {z // z ∈ D}) := R x.val y.val
  obtain ⟨w,wm,v,wv,hi⟩ := accessible rel (induced ht D) (restrictMarks D M) pos mc (by simpa using dc) test
  let val : {z // z ∈ D} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have inc : (nb (rev rel) v).map val ⊆ nb (rev R) v.val := by
    intro z hz; obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact (mem_nb _ _ _).mpr ((mem_nb (rev rel) v x).mp hx)
  have bound := card_le_card inc; rw [card_map] at bound
  refine ⟨w.val,(mem_filter.mp wm).2,v.val,wv,hi.trans bound,?_⟩
  have notLow : v.val ∉ B := mem_compl.mp v.property
  exact Nat.le_of_not_lt (fun hv => notLow (mem_filter.mpr ⟨mem_univ _,hv⟩))

/-- At the one-sided cutoff two spare marks can be saved when k≥7. -/
theorem fewer (k : ℕ) (hk : 7 ≤ k) : ScoreTest (2*k) (k-2) k := by
  intro b
  have hb := b.isLt
  change 2*b.val*(k-1) < b.val*(b.val-1)+2*(2*k-b.val)*(k-2-1)
  by_cases zero : b.val=0
  · rw [zero]; simp; omega
  · let h := 2*k-1-b.val
    have decomp : b.val+h+1=2*k := by dsimp [h]; omega
    have h0 : b.val-1+1=b.val := by omega
    have h1 : k-1+1=k := by omega
    have h2 : 2*k-b.val=h+1 := by omega
    have h3 : k-2-1+3=k := by omega
    rw [h2]
    have sq : 5*h ≤ h*h + 6 := by
      by_cases small : h ≤ 4
      · have split : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 := by omega
        rcases split with e|e|e|e|e <;> (rw [e]; all_goals decide)
      · have hh := Nat.mul_le_mul_right h (show 5 ≤ h by omega); omega
    nlinarith only [hk,sq,decomp,congrArg (fun z => b.val*z) decomp,congrArg (fun z => b.val*z) h0,
      congrArg (fun z => 2*b.val*z) h1,congrArg (fun z => 2*(h+1)*z) h3,congrArg (fun z => h*z) decomp]

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
