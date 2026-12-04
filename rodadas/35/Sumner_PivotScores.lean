import Sumner_Pivot

namespace SumnerLocal.ThreeArmBounds.Pivot
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped BigOperators

/-- The necessary part of Landau's tournament-score inequalities in
permutation-invariant form. Taking the least scores gives the prefix version. -/
structure Admissible {M : ℕ} (d : Fin M → ℕ) : Prop where
  bounded : ∀ i, d i < M
  total : 2 * (∑ i, d i) = M*(M-1)
  subset : ∀ S : Finset (Fin M), S.card*(S.card-1) ≤ 2*(∑ i ∈ S, d i)

/-- Count the two possible ordered appearances of each pair of vertices. -/
theorem internal_count {V : Type} [Fintype V] (R : V → V → Prop) [DecidableRel R]
    (ht : Tournament R) (S : Finset V) :
    2*(∑ i ∈ S, (S.filter (R i)).card)=S.card*(S.card-1) := by
  classical
  let w (i j : V) := if R i j then 1 else 0
  have pair (i j : V) : w i j + w j i = if j ≠ i then 1 else 0 := by
    by_cases eq : j=i
    · subst j; simp [w,show ¬ R i i from fun h => ((ht i i).mp h).1 rfl]
    · by_cases h : R i j
      · simp [w,h,((ht _ _).mp h).2,eq]
      · simp [w,h,(ht j i).mpr ⟨eq,h⟩,eq]
  have count : 2*(∑ i ∈ S, ∑ j ∈ S, w i j) = S.card*(S.card-1) := by
    rw [two_mul]
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]; simp_rw [← sum_add_distrib,pair,sum_boole]
    calc
      _ = ∑ _i ∈ S, (S.card-1) := by
        apply sum_congr rfl; intro i hi; rw [filter_ne',card_erase_of_mem hi]; simp
      _ = _ := by simp
  simpa [w,sum_boole] using count

theorem scores_valid {M : ℕ} (R : Fin M → Fin M → Prop) (ht : Tournament R) :
    Admissible (fun i => (nb R i).card) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i
    have h := RootDegrees.degree_total R ht i
    rw [Fintype.card_fin] at h
    omega
  · simpa [nb,Attachment.Turn.Labels.LeafSlots.nb] using internal_count R ht univ
  · intro S
    rw [← internal_count R ht S]
    apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro i _
    exact card_le_card (fun _ h => (mem_nb _ _ _).mpr (mem_filter.mp h).2)

/-- If no admissible score vector can avoid every chosen pivot interval,
then the original oriented graph embeds in every host of order at least M. -/
theorem union {X A : Type} {T : X → X → Prop} (P : A → Rule T) (M : ℕ)
    (hit : ∀ d : Fin M → ℕ, Admissible d → ∃ i k,
      (P k).outgoing ≤ d i ∧ d i+(P k).incoming < M) : Universal T M := by
  apply of_exact
  intro R ht
  obtain ⟨i,k,out,into⟩ := hit _ (scores_valid R ht)
  have sum := RootDegrees.degree_total R ht i
  rw [Fintype.card_fin] at sum
  exact (P k).realize R ht i (by omega) out

end SumnerLocal.ThreeArmBounds.Pivot
