import Mathlib.Data.Finset.Card

namespace SumnerLocal.Round98
/-- Transport the whole orientation and the reversal mask together. -/
def toggle (arc : V → V → Bool) (mask : V → V → Bool) (x y : V) := xor (arc x y) (mask x y)

theorem transport_toggles {V W : Type*} (e : V ≃ W)
    (a m : V → V → Bool) (b n : W → W → Bool)
    (ha : ∀ x y, b (e x) (e y) = a x y) (hm : ∀ x y, n (e x) (e y) = m x y) :
    ∀ x y, toggle b n (e x) (e y) = toggle a m x y := by
  intro x y
  simp [toggle, ha, hm]

/-- A transported reserve has the same number of supporters at each transported exterior. -/
theorem support_transport {V W : Type*} (e : V ≃ W)
    (a : V → V → Bool) (b : W → W → Bool) (ha : ∀ x y, b (e x) (e y) = a x y)
    (Z : Finset V) (x : V) :
    ((Z.map e.toEmbedding).filter (fun y => b (e x) y = true)).card =
      (Z.filter (fun y => a x y = true)).card := by
  classical
  have h : (Z.map e.toEmbedding).filter (fun y => b (e x) y = true) =
      (Z.filter (fun y => a x y = true)).map e.toEmbedding := by
    ext w
    obtain ⟨y,rfl⟩ := e.surjective w
    simp [ha]
  rw [h, Finset.card_map]

set_option linter.hashCommand false
#print axioms transport_toggles
#print axioms support_transport
end SumnerLocal.Round98
