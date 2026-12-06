import Sumner_TwoLeafPools

namespace SumnerLocal.Round97
open Finset

/-- Pointwise test for creating a proposed reserve after simultaneous flips.
Before/after map each exterior vertex to its supporters in the proposed set.
Losses and gains are computed from the final orientation. -/
theorem replacement_quota {X V : Type*} [DecidableEq V] (outside : Finset X)
    (before after : X → Finset V) (k : Nat) :
    (∀ x ∈ outside, k ≤ (after x).card) ↔
    ∀ x ∈ outside, k + (before x \ after x).card ≤
       (before x).card + (after x \ before x).card := by
  have balance (x : X) : (before x \ after x).card + (after x).card =
      (before x).card + (after x \ before x).card := by
    have h := card_sdiff_add_card_inter (before x) (after x)
    have g := card_sdiff_add_card_inter (after x) (before x)
    rw [inter_comm (after x)] at g
    omega
  constructor
  · intro h x hx
    have := h x hx
    rw [← balance x]
    omega
  · intro h x hx
    have b := h x hx
    rw [← balance x] at b
    omega

set_option linter.hashCommand false
#print axioms replacement_quota
end SumnerLocal.Round97
