import Sumner_TwoParentBranch
import Sumner_OrderThirteenPieces

namespace SumnerLocal.ThreeArmBounds.Pivot.OrderThirteen
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

private abbrev Target := TwoParents.Nodes (Bool ⊕ Fin 4) 4 3
private abbrev Model : Target → Target → Prop :=
  TwoParents.Arc (TwoParents.branch (edge part)) (.inl false) (.inl true) false true

private def role : Fin 13 → Target :=
  ([.inl (.inl false), .inl (.inl true), .inl (.inr 0),
    .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3),
    .inr (.inr 0), .inr (.inr 1), .inr (.inr 2),
    .inl (.inr 1), .inl (.inr 2), .inl (.inr 3)] : List Target).get

/-- The original labelled tree is a subrelation of the marked-core model. -/
theorem labelled_arrows : ∀ i j, edge first i j → Model (role i) (role j) := by decide

/-- The first residual of the full round-44 screen, in every host of order at least 24. -/
theorem first_in_24 : Universal (edge first) 24 :=
  TwoParents.by_degree_window (edge part) (edge first) 6 4 3 24 4 7 (by exact @part_bound) gate
    ⟨role,(by decide : ∀ i j,role i=role j → i=j)⟩ labelled_arrows
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The global reversal has exactly the original labels of another residual. -/
theorem inverse_in_24 : Universal (edge inverse) 24 := by
  intro V _ R ht room
  obtain ⟨f,h⟩ := first_in_24 (fun x y => R y x) (tournament_reverse ht) room
  exact ⟨f,fun i j ij => h j i ((reversed i j).mp ij)⟩

end SumnerLocal.ThreeArmBounds.Pivot.OrderThirteen
