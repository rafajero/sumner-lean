import Sumner_TwoLeafPools
namespace SumnerLocal.Round100
open Finset

/-- Two spines differ at one endpoint. C counts supporters of the unchanged
endpoint among the sites free in both spines. The two indicators account for
the occupied vertex exchanged with the free one. When the other pool alone
has size at least 2*k, this criterion decides Hall for the repaired spine. -/
theorem endpoint_exchange {V : Type*} [DecidableEq V]
    (A B : Finset V) (k c : Nat) (oldFree newFree : Bool)
    (left : 2*k ≤ A.card) (oldQuota : k ≤ c + oldFree.toNat)
    (right : B.card = c + newFree.toNat) :
    (k ≤ A.card ∧ k ≤ B.card ∧ 2*k ≤ (A ∪ B).card) ↔
      ¬ (c + oldFree.toNat = k ∧ oldFree = true ∧ newFree = false) := by
  have unionBound : A.card ≤ (A ∪ B).card := card_le_card (subset_union_left A B)
  cases oldFree <;> cases newFree <;> simp_all [Bool.toNat] <;> omega

/-- Concrete form for a common free set C and a fixed neighbor set N. -/
theorem endpoint_pools {V : Type*} [DecidableEq V]
    (A C N : Finset V) (g v : V) (k : Nat) (hg : g ∉ C) (hv : v ∉ C)
    (left : 2*k ≤ A.card) (quota : k ≤ ((insert g C) ∩ N).card) :
    (k ≤ A.card ∧ k ≤ ((insert v C) ∩ N).card ∧
       2*k ≤ (A ∪ ((insert v C) ∩ N)).card) ↔
      ¬ (((insert g C) ∩ N).card = k ∧ g ∈ N ∧ v ∉ N) := by
  classical
  have count (x : V) (hx : x ∉ C) :
      ((insert x C) ∩ N).card = (C ∩ N).card + (decide (x ∈ N)).toNat := by
    by_cases h : x ∈ N
    · rw [insert_inter_of_mem h, card_insert_of_not_mem]
      · simp [h]
      · simp [hx]
    · rw [insert_inter_of_not_mem h]
      simp [h]
  have h := endpoint_exchange A ((insert v C) ∩ N) k (C ∩ N).card
    (decide (g ∈ N)) (decide (v ∈ N)) left (by rwa [← count g hg]) (count v hv)
  simpa [← count g hg] using h

set_option linter.hashCommand false
#print axioms endpoint_pools
#print axioms endpoint_exchange
end SumnerLocal.Round100
