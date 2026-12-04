import Sumner_FourGroups

namespace SumnerLocal.ThreeArmBounds.FourWings
open SinkExtension

private def oldWing {a} : AlternatingSpine.Wing a → Wing a 1
  | .joint => joint
  | .tip => tip
  | .mark => .inr (.inr 0)
  | .leaf i => .inr (.inl i)

private noncomputable def oldEquiv (a) : AlternatingSpine.Wing a ≃ Wing a 1 where
  toFun := oldWing
  invFun
    | .inl true => .joint
    | .inl false => .tip
    | .inr (.inl i) => .leaf i
    | .inr (.inr _) => .mark
  left_inv := by rintro (_|_|_|i) <;> rfl
  right_inv := by rintro ((_|_)|i|j) <;> try rfl
                  exact congrArg (fun t : Fin 1 => Sum.inr (Sum.inr t)) (Subsingleton.elim _ _)

noncomputable def previousLabels (a b) : AlternatingSpine.Nodes a b ≃ Nodes a 1 1 b :=
  Equiv.sumCongr (oldEquiv a) (oldEquiv b)

theorem previous_edges {a b} (i j : AlternatingSpine.Nodes a b) : AlternatingSpine.Arc i j ↔
    Arc (previousLabels a b i) (previousLabels a b j) := by
  rcases i with ((_|_|_|i)|(_|_|_|i)) <;> rcases j with ((_|_|_|j)|(_|_|_|j)) <;>
    simp [previousLabels,oldEquiv,oldWing,AlternatingSpine.Arc,AlternatingSpine.inward,
      AlternatingSpine.Wing.parent,Arc,inward,parent,joint,tip]

end SumnerLocal.ThreeArmBounds.FourWings
