import Sumner_SpineTrace

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy
open Finset Graft
open scoped BigOperators

/-- Finite arithmetic certificate for reaching a vertex of indegree at least k
from a given set of s marks in a host of order at least n. -/
def ScoreTest (n s k : ℕ) : Prop := ∀ b : Fin (2*k),
  2*b.val*(k-1) < b.val*(b.val-1)+2*(n-b.val)*(s-1)

private theorem internal_edges {V : Type} [Fintype V] (R : V → V → Prop) [DecidableRel R]
    (ht : Tournament R) (B : Finset V) :
    2*(∑ i ∈ B, (B.filter (fun j => R j i)).card) = B.card*(B.card-1) := by
  classical
  let w (i j : V) := if R j i then 1 else 0
  have pair (i j : V) : w i j + w j i = if j ≠ i then 1 else 0 := by
    by_cases eq : j=i
    · subst j; simp [w,show ¬ R i i from fun h => ((ht i i).mp h).1 rfl]
    · by_cases h : R j i
      · simp [w,h,((ht _ _).mp h).2,eq]
      · simp [w,h,(ht i j).mpr ⟨Ne.symm eq,h⟩,eq]
  have count : 2*(∑ i ∈ B, ∑ j ∈ B, w i j) = B.card*(B.card-1) := by
    rw [two_mul]
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]; simp_rw [← sum_add_distrib,pair,sum_boole]
    calc
      _ = ∑ _i ∈ B, (B.card-1) := by
        apply sum_congr rfl; intro i hi; rw [filter_ne',card_erase_of_mem hi]; simp
      _ = _ := by simp
  simpa [w,sum_boole] using count

/-- Either a mark points to a suitable centre, or the low-degree vertices
receive too many internal and external arcs for their degree budget. -/
theorem accessible {V : Type} [Fintype V] (R : V → V → Prop)
    (ht : Tournament R) (M : Finset V) {n s k : ℕ} (pos : 0 < k)
    (marks : s ≤ M.card) (space : n ≤ Fintype.card V) (test : ScoreTest n s k) :
    ∃ w ∈ M, ∃ v, R w v ∧ k ≤ (LeafSlots.nb (fun i j => R j i) v).card := by
  classical
  let pred (v : V) := univ.filter (fun x => R x v)
  let B := univ.filter (fun x => (pred x).card < k)
  have low (v : V) : v ∈ B ↔ (pred v).card < k := by simp [B]
  by_contra! fail
  have dominates {z w : V} (hz : z ∉ B) (wm : w ∈ M) (ne : z ≠ w) : R z w := by
    apply (ht _ _).mpr ⟨ne,?_⟩
    intro h; exact hz ((low z).mpr (fail w wm z h))
  have outside : (M \ B).card ≤ 1 := by
    by_contra! h
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp h
    obtain ⟨am,ab⟩ := mem_sdiff.mp ha
    obtain ⟨bm,bb⟩ := mem_sdiff.mp hb
    exact ((ht _ _).mp (dominates ab bm ne)).2 (dominates bb am ne.symm)
  have enough : s-1 ≤ (B ∩ M).card := by
    have eq := card_sdiff_add_card_inter M B
    rw [inter_comm M B] at eq; omega
  have bsmall : B.card ≤ 2*k-1 :=
    low_bound (fun x y => R y x) (orient_law ht false) B k (fun i hi => (low i).mp hi)
  have row (i : V) (hi : i ∈ B) :
      (B.filter (fun j => R j i)).card + (if i ∈ M then Bᶜ.card else 0) ≤ k-1 := by
    have bound := (low i).mp hi
    have sub : B.filter (fun j => R j i) ⊆ pred i := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    by_cases hm : i ∈ M
    · have disj : Disjoint (B.filter (fun j => R j i)) Bᶜ := by
        apply disjoint_left.mpr; intro z hz zc; exact (mem_compl.mp zc) (mem_filter.mp hz).1
      have inc : B.filter (fun j => R j i) ∪ Bᶜ ⊆ pred i := by
        intro z hz; rcases mem_union.mp hz with hz | hz
        · exact sub hz
        · have nb := mem_compl.mp hz
          exact mem_filter.mpr ⟨mem_univ _,dominates nb hm (fun eq => nb (eq ▸ hi))⟩
      have le := card_le_card inc
      rw [card_union_of_disjoint disj] at le
      simp [hm]; omega
    · simpa [hm] using (card_le_card sub).trans (show (pred i).card ≤ k-1 by omega)
  have sum := sum_le_sum row
  rw [sum_add_distrib] at sum
  have extras : (∑ i ∈ B, if i ∈ M then Bᶜ.card else 0) = (B ∩ M).card * Bᶜ.card := by
    rw [← sum_filter]; simp [filter_mem_eq_inter]
  rw [extras,sum_const,Nat.nsmul_eq_mul] at sum
  have pairs := internal_edges R ht B
  have ex : (n-B.card)*(s-1) ≤ (B ∩ M).card * Bᶜ.card := by
    rw [Nat.mul_comm,card_compl]; exact Nat.mul_le_mul enough (Nat.sub_le_sub_right space _)
  have bad := test ⟨B.card,by omega⟩
  simp only at bad
  have tot := Nat.mul_le_mul_left 2 sum
  rw [Nat.mul_add,pairs] at tot
  simp only [Nat.mul_assoc] at bad
  omega

/-- In order 2k, k−1 marked tails always suffice when k≥4. -/
theorem twice (k : ℕ) (hk : 4 ≤ k) : ScoreTest (2*k) (k-1) k := by
  intro b
  have hb := b.isLt
  change 2*b.val*(k-1) < b.val*(b.val-1)+2*(2*k-b.val)*(k-1-1)
  by_cases zero : b.val=0
  · rw [zero]; simp; omega
  · let h := 2*k-1-b.val
    have decomp : b.val+h+1=2*k := by dsimp [h]; omega
    have h0 : b.val-1+1=b.val := by omega
    have h1 : k-1+1=k := by omega
    have h2 : 2*k-b.val=h+1 := by omega
    have h3 : k-1-1+2=k := by omega
    rw [h2]
    have sq : 3*h ≤ h*h + 2 := by
      by_cases hsmall : h ≤ 2
      · have split : h=0 ∨ h=1 ∨ h=2 := by omega
        rcases split with hh|hh|hh <;> (rw [hh]; all_goals decide)
      · have hh := Nat.mul_le_mul_right h (show 3 ≤ h by omega); omega
    nlinarith only [hk,sq,decomp,congrArg (fun z => b.val*z) decomp,congrArg (fun z => b.val*z) h0, congrArg (fun z => 2*b.val*z) h1,
      congrArg (fun z => 2*(h+1)*z) h3,congrArg (fun z => h*z) decomp]

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy
