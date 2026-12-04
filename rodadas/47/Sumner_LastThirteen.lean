import Sumner_StarFamilies
import Sumner_PivotPieces

namespace SumnerLocal.ThreeArmBounds.StarPacking.LastThirteen
open SinkExtension

def first : Arm := ⟨3,by decide,false,none⟩
def second : Arm := ⟨3,by decide,true,some 0⟩
def rest := Arms.pair first second
abbrev Host := Option ((Option (Fin 3) ⊕ Option (Fin 3)) ⊕ Option (Fin 3))
def pattern : Host → Host → Prop := Tree rest.arc rest.mark 3 true (some 0)

private instance (k b) : DecidableRel (Arc k b) := by
  rintro (_|i) (_|j) <;> unfold Arc <;> infer_instance

private noncomputable instance decidablePattern : DecidableRel pattern := by
  rintro (_|((i|j)|k)) (_|((l|m)|n)) <;>
    unfold pattern Tree Sink ForestBudget.Split Arms.arc rest Mark Arms.mark <;>
    dsimp only [Arms.pair,Sum.elim,ForestBudget.Split] <;> infer_instance

def labels : Fin 13 → Host :=
  ([some (.inl (.inl none)), none,
    some (.inl (.inl (some 0))), some (.inl (.inl (some 1))), some (.inl (.inl (some 2))),
    some (.inl (.inr (some 0))), some (.inr (some 0)),
    some (.inl (.inr none)), some (.inr none),
    some (.inl (.inr (some 1))), some (.inl (.inr (some 2))),
    some (.inr (some 1)), some (.inr (some 2))] : List Host).get

def case7 : Pivot.Edges 13 := [(0,1),(2,0),(3,0),(4,0),(5,1),(6,1),(7,5),(8,6),(7,9),(7,10),(8,11),(8,12)]
def case8 : Pivot.Edges 13 := [(1,0),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(6,8),(9,7),(10,7),(11,8),(12,8)]

theorem bijective : Function.Bijective labels :=
  ⟨by decide,by decide⟩

theorem edges7 : ∀ u v, Pivot.edge case7 u v ↔ pattern (labels u) (labels v) := by decide
theorem edges8 : ∀ u v, Pivot.edge case8 u v ↔ Pivot.edge case7 v u := by decide

theorem case7_in_24 : Universal (Pivot.edge case7) 24 := by
  intro V _ R ht size
  obtain ⟨g,edges⟩ := family rest true (some 0) R ht (by
    change 2*Fintype.card Host-2≤_; simpa [Host] using size)
  exact ⟨(⟨labels,bijective.1⟩ : Fin 13 ↪ Host).trans g,fun u v uv =>
    edges _ _ ((edges7 u v).mp uv)⟩

theorem case8_in_24 : Universal (Pivot.edge case8) 24 := by
  intro V _ R ht size
  obtain ⟨g,edges⟩ := case7_in_24 (fun u v => R v u) (tournament_reverse ht) size
  exact ⟨g,fun u v uv => edges v u ((edges8 u v).mp uv)⟩

end SumnerLocal.ThreeArmBounds.StarPacking.LastThirteen
