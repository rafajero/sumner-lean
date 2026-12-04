import Sumner_LeafCertificates

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafCertificates
open Finset MixedBrooms SinkExtension LeafTransfer MixedBrooms.Attachment.Graft

/-- From the original Sumner bound alone, new leaves on the previously
empty side are guaranteed whenever their count plus the number of protected
old labels reaches the order of the original tree. -/
theorem pure_uniform {X : Type} [Fintype X] {D : X → X → Prop} (p : X) (b : Bool)
    (incident : ∀ i j,D i j → (i=p → b=false) ∧ (j=p → b=true))
    (order : 2≤Fintype.card X) (old : Universal D (2*Fintype.card X-2))
    (protectedLabels : Finset X) (safe : ∀ i∈protectedLabels,i=p ∨ orient D (!b) p i)
    (t : ℕ) (enough : Fintype.card X≤protectedLabels.card+t) :
    Universal (LeafTransfer.Add D p b t) (2*(Fintype.card X+t)-2) := by
  classical
  let code (x : X) : Option X := if x=p then none else some x
  have inj : Function.Injective code := by
    intro i j eq
    by_cases hi : i=p <;> by_cases hj : j=p <;> simp_all [code]
  have maps (i j : X) (e : D i j) : Model D b (code i) (code j) := by
    obtain ⟨l,r⟩ := incident i j e
    by_cases hi : i=p <;> by_cases hj : j=p
    · exact False.elim (Bool.noConfusion ((l hi).symm.trans (r hj)))
    · simpa only [code,if_pos hi,if_neg hj,Model] using l hi
    · simpa only [code,if_neg hi,if_pos hj,Model] using r hj
    · simpa only [code,if_neg hi,if_neg hj,Model] using e
  let c : Cut D p b D := ⟨⟨code,inj⟩,by simp [code],maps⟩
  exact @uniform X X _ D D p b c (Function.Embedding.refl _) (fun _ _ h => h) order
    (by exact @old) protectedLabels safe t enough

end SumnerLocal.ThreeArmBounds.Pivot.LeafCertificates
