import Sumner_AlternatingForest

namespace SumnerLocal.ThreeArmBounds.AlternatingSpine
open Finset MixedBrooms SinkExtension Attachment.Graft

/-- Root at the left endpoint u, retaining the orientation on the original labels. -/
private def par {a b} : Nodes a b → Nodes a b
  | .inl .tip | .inl .joint | .inl (.leaf _) => .inl .tip
  | .inl .mark | .inr .joint => .inl .joint
  | .inr .tip | .inr .mark => .inr .joint
  | .inr (.leaf _) => .inr .tip

private def rank {a b} : Nodes a b → ℕ
  | .inl .tip => 0
  | .inl .joint | .inl (.leaf _) => 1
  | .inl .mark | .inr .joint => 2
  | .inr .tip | .inr .mark => 3
  | .inr (.leaf _) => 4

noncomputable def rooting (a b) : Rooting (@Arc a b) where
  root := .inl .tip
  parent := par
  rank := rank
  fixed := rfl
  before := by rintro ((_|_|_|i)|(_|_|_|j)) ne <;> simp_all [par,rank]
  underlying := by
    rintro ((_|_|_|i)|(_|_|_|j)) ((_|_|_|s)|(_|_|_|t)) <;> simp [Arc,inward,Wing.parent,par]
  asymmetric := by
    rintro ((_|_|_|i)|(_|_|_|j)) ((_|_|_|s)|(_|_|_|t)) <;> simp [Arc,inward,Wing.parent]

private noncomputable def leftLeaf {a b} : Fin a ↪ Nodes a b :=
  ⟨fun i => .inl (.leaf i),fun _ _ h => Wing.leaf.inj (Sum.inl.inj h)⟩

private theorem dominant (a b : ℕ) (ba : b≤a) :
    Universal (@Arc a b) (2*(a+b+6)-2) := by
  apply Deferred.extremes (2*(a+b+6)-2) (b+5) (sinkRule a b) (sourceRule a b)
  · change a+b+5+max a b≤_; omega
  · rfl
  · rfl
  · change b+a+5+max b a≤_; omega
  intro R ht degree
  classical
  let L := univ.map (@leftLeaf a b)
  have cardL : L.card=a := by simp [L]
  have member (x : Nodes a b) : x∈L ↔ ∃ i : Fin a, Sum.inl (Wing.leaf i)=x := by
    simp [L,leftLeaf]
  apply Deferred.leaves (rooting a b) L false _ _ _ _ (by rw [order]; omega) R ht
  · rw [order,Fintype.card_fin]
  · rw [order,cardL,show a+b+6-a-1=b+5 by omega]; exact degree
  · change Sum.inl Wing.tip∉L
    rw [member]; simp
  · intro i h
    obtain ⟨j,rfl⟩ := (member i).mp h
    rfl
  · intro i h
    obtain ⟨j,rfl⟩ := (member i).mp h
    constructor
    · intro e
      cases e
    · rfl
  · intro i _ h
    obtain ⟨j,eq⟩ := (member _).mp h
    change Sum.inl (Wing.leaf j) = par i at eq
    rcases i with (t|t) <;> cases t <;> cases eq

/-- Every pair of end leaf counts, even a zero count, satisfies Sumner's bound. -/
theorem at_sumner (a b : ℕ) : Universal (@Arc a b) (2*(a+b+6)-2) := by
  rcases le_total b a with ba | ab
  · exact @dominant a b ba
  · intro V _ R ht room
    obtain ⟨f,edges⟩ := dominant b a ab (fun u v => R v u) (tournament_reverse ht) (by omega)
    exact ⟨(Equiv.sumComm _ _).toEmbedding.trans f,fun u v uv => edges _ _ ((flip u v).mp uv)⟩

theorem sumner_by_order (a b) : Universal (@Arc a b) (2*Fintype.card (Nodes a b)-2) := by
  rw [order]
  exact @at_sumner a b

end SumnerLocal.ThreeArmBounds.AlternatingSpine
