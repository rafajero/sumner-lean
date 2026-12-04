import Sumner_RootBridge
import Sumner_OutLeafBounds

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired
open Graft
variable {V : Type} [Fintype V]

/-- The private leaf enters its junction for any two lengths from round 26;
with both lengths zero it may instead leave the junction (round 27). -/
inductive Arm
  | inward (s r : ℕ)
  | outward

noncomputable def extra : Arm → ℕ := Arm.rec (fun s r => s+r) 0

noncomputable def model : Arm → Shape := Arm.rec Interior.Long.arm OutLeaf.arm

theorem arm_order (U : Arm) : Fintype.card (model U).Nodes = extra U+11 := by
  cases U with
  | inward s r =>
    change Fintype.card (Tail.grow (Interior.branch (Interior.Long.family (s+1))) r).Nodes = s+r+11
    rw [Tail.size]; simp [Interior.branch]; omega
  | outward => simp [model,OutLeaf.arm,Labels,extra]

theorem arm_marks (U : Arm) : Guaranteed (Copy (model U)) (extra U+7) (2*extra U+16) := by
  cases U with
  | inward s r =>
    simpa only [model,extra,Nat.mul_add] using (Interior.Long.marked_arm s r)
  | outward => exact OutLeaf.marked_arm

/-- A general remainder of order b may use up to b+4 candidate roots when it
is attached to one of these arms at the original Sumner cutoff. -/
theorem with_remainder (A : Arm) (B : Shape) {q K : ℕ}
    (right : Guaranteed (Copy B) q K) (marks : q ≤ Fintype.card B.Nodes+4)
    (cutoff : K+2 ≤ extra A+11+2*Fintype.card B.Nodes)
    (R : V → V → Prop) (ht : Tournament R) (d : Bool)
    (room : 2*(extra A+11+Fintype.card B.Nodes)-2 ≤ Fintype.card V) :
    ∃ z, Copy (Bridge.joined (model A) B d) V R z := by
  apply Bridge.sumner_bridge (arm_marks A) right _ _ _ R ht d
  all_goals rw [arm_order]; omega

theorem order (A B : Arm) (d : Bool) :
    Fintype.card (Bridge.joined (model A) (model B) d).Nodes = 22+extra A+extra B := by
  rw [Bridge.order,arm_order,arm_order]; omega

/-- Two arms joined at their tips. At least one endpoint of the joining edge
can additionally be prescribed to lie in any n−9 marked candidates. -/
theorem marked_pair (R : V → V → Prop) (ht : Tournament R) (A B : Arm) (d : Bool) (M : Finset V)
    (marks : 22+extra A+extra B-9 ≤ M.card)
    (room : 2*(22+extra A+extra B)-10 ≤ Fintype.card V) :
    Bridge.Marked R (model A) (model B) d M := by
  apply Bridge.marked_bridge (arm_marks A) (arm_marks B) R ht d M
  · omega
  all_goals simp only [arm_order]; omega

theorem two_arms (R : V → V → Prop) (ht : Tournament R) (A B : Arm) (d : Bool)
    (room : 2*(22+extra A+extra B)-10 ≤ Fintype.card V) :
    ∃ z, Copy (Bridge.joined (model A) (model B) d) V R z := by
  apply Bridge.forget_mark (M:=Finset.univ)
  exact marked_pair R ht A B d _ (by simp only [Finset.card_univ]; omega) room

/-- Example with the reversed leaf in precisely one arm and either bridge direction. -/
theorem twentytwo_in_thirtyfour (R : V → V → Prop) (ht : Tournament R) (d : Bool)
    (room : 34 ≤ Fintype.card V) :
    ∃ z, Copy (Bridge.joined (model (.inward 0 0)) (model .outward) d) V R z :=
  two_arms R ht (.inward 0 0) .outward d room

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired
