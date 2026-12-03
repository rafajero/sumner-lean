import Sumner_LeafyBend
import Sumner_RunSharp

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy
open Graft

private theorem grow {n N s k : ℕ} (room : n ≤ N) (test : ScoreTest n s k) :
    ScoreTest N s k := by
  intro b
  exact (test b).trans_le (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right room _))) _)

private theorem forget {A : Shape} {d : Bool} {t m n : ℕ}
    (good : Guaranteed (Copy (bend d A t)) m n) : Guaranteed (Copy (extend d A)) m n := by
  intro V _ R ht M hm room
  obtain ⟨w,wm,f,root,edges⟩ := good V R ht M hm room
  let g : (extend d A).Nodes ↪ V := ⟨fun i => f (.inr i),fun _ _ h => Sum.inr.inj (f.injective h)⟩
  exact ⟨w,wm,g,root,fun i j h => edges _ _ (Or.inl ⟨i,j,rfl,rfl,h⟩)⟩

theorem sharp_marks (r m N : ℕ) (size : 2*r+9 ≤ N) :
    Guaranteed (Copy (stem (forkShape false) false r)) m N ↔ r+4 ≤ m := by
  refine ⟨Run.lower,?_⟩
  intro enough U _ R ht M hm room
  exact short_run r U R ht M (enough.trans hm) (size.trans room)

/-- Removing the extra leaf and reoptimising gives a separate bound for the
exact labelled tree from round 20, with no empty-leaf labels in its type. -/
theorem unleafed {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r : ℕ) (room : 2*r+16 ≤ Fintype.card V) :
    HubCopy R true (extend true (stem (forkShape false) false r)) 4 0 := by
  have cut := twice (r+4+0+1) (by omega)
  have body := marked_bend (short_run r) true 0 (n := 2*r+11)
    (by omega) (grow (by omega) cut)
  apply hub R ht true (forget body) 4 0 <;> omega

theorem seventeen_in_twentytwo {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (room : 22 ≤ Fintype.card V) : HubCopy R true (extend true (stem (forkShape false) false 3)) 4 0 :=
  unleafed R ht 3 room

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy
