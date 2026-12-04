import Sumner_NearChildren

namespace SumnerLocal.ThreeArmBounds.Pivot.NearLeaf
open SinkExtension

set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

private noncomputable def m0 : Option (Fin 16) → Fin 17 :=
  fun i => i.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get
private theorem at0In : Universal (LeafStep.Child (edge g0) 0 false) 32 :=
  @LeafStep.labelled 16 32 g0 0 false g1 m0 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g1 (m0 (some a.1)) (m0 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case0In)

private theorem at0Out : Universal (LeafStep.Child (edge g0) 0 true) 32 :=
  @LeafStep.labelled 16 32 g0 0 true g23 m0 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g23 (m0 (some a.1)) (m0 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case0Out)

private noncomputable def m1 : Option (Fin 16) → Fin 17 :=
  fun i => i.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get
private theorem at1In : Universal (LeafStep.Child (edge g0) 1 false) 32 :=
  @LeafStep.labelled 16 32 g0 1 false g34 m1 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g34 (m1 (some a.1)) (m1 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case1In)

private theorem at1Out : Universal (LeafStep.Child (edge g0) 1 true) 32 :=
  @LeafStep.labelled 16 32 g0 1 true g45 m1 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g45 (m1 (some a.1)) (m1 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case1Out)

private noncomputable def m2 : Option (Fin 16) → Fin 17 :=
  fun i => i.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get
private theorem at2In : Universal (LeafStep.Child (edge g0) 2 false) 32 :=
  @LeafStep.labelled 16 32 g0 2 false g52 m2 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g52 (m2 (some a.1)) (m2 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case2In)

private theorem at2Out : Universal (LeafStep.Child (edge g0) 2 true) 32 :=
  @LeafStep.labelled 16 32 g0 2 true g62 m2 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g62 (m2 (some a.1)) (m2 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case2Out)

private noncomputable def m3 : Option (Fin 16) → Fin 17 :=
  fun i => i.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get
private theorem at3In : Universal (LeafStep.Child (edge g0) 3 false) 32 :=
  @LeafStep.labelled 16 32 g0 3 false g71 m3 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g71 (m3 (some a.1)) (m3 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case3In)

private theorem at3Out : Universal (LeafStep.Child (edge g0) 3 true) 32 :=
  @LeafStep.labelled 16 32 g0 3 true g78 m3 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g78 (m3 (some a.1)) (m3 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case3Out)

private noncomputable def m4 : Option (Fin 16) → Fin 17 :=
  fun i => i.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get
private theorem at4In : Universal (LeafStep.Child (edge g0) 4 false) 32 :=
  @LeafStep.labelled 16 32 g0 4 false g85 m4 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g85 (m4 (some a.1)) (m4 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case4In)

private theorem at4Out : Universal (LeafStep.Child (edge g0) 4 true) 32 :=
  @LeafStep.labelled 16 32 g0 4 true g92 m4 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g92 (m4 (some a.1)) (m4 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case4Out)

private noncomputable def m5 : Option (Fin 16) → Fin 17 :=
  fun i => i.elim 16 ([0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get
private theorem at5In : Universal (LeafStep.Child (edge g0) 5 false) 32 :=
  @LeafStep.labelled 16 32 g0 5 false g85 m5 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g85 (m5 (some a.1)) (m5 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case4In)

private theorem at5Out : Universal (LeafStep.Child (edge g0) 5 true) 32 :=
  @LeafStep.labelled 16 32 g0 5 true g92 m5 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g92 (m5 (some a.1)) (m5 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case4Out)

private noncomputable def m6 : Option (Fin 16) → Fin 17 :=
  fun i => i.elim 16 ([0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get
private theorem at6In : Universal (LeafStep.Child (edge g0) 6 false) 32 :=
  @LeafStep.labelled 16 32 g0 6 false g85 m6 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g85 (m6 (some a.1)) (m6 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case4In)

private theorem at6Out : Universal (LeafStep.Child (edge g0) 6 true) 32 :=
  @LeafStep.labelled 16 32 g0 6 true g92 m6 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g92 (m6 (some a.1)) (m6 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case4Out)

private noncomputable def m7 : Option (Fin 16) → Fin 17 :=
  fun i => i.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get
private theorem at7In : Universal (LeafStep.Child (edge g0) 7 false) 32 :=
  @LeafStep.labelled 16 32 g0 7 false g99 m7 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g99 (m7 (some a.1)) (m7 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case7In)

private theorem at7Out : Universal (LeafStep.Child (edge g0) 7 true) 32 :=
  @LeafStep.labelled 16 32 g0 7 true g112 m7 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g112 (m7 (some a.1)) (m7 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case7Out)

private noncomputable def m8 : Option (Fin 16) → Fin 17 :=
  fun i => i.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get
private theorem at8In : Universal (LeafStep.Child (edge g0) 8 false) 32 :=
  @LeafStep.labelled 16 32 g0 8 false g121 m8 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g121 (m8 (some a.1)) (m8 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case8In)

private theorem at8Out : Universal (LeafStep.Child (edge g0) 8 true) 32 :=
  @LeafStep.labelled 16 32 g0 8 true g129 m8 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g129 (m8 (some a.1)) (m8 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case8Out)

private noncomputable def m9 : Option (Fin 16) → Fin 17 :=
  fun i => i.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get
private theorem at9In : Universal (LeafStep.Child (edge g0) 9 false) 32 :=
  @LeafStep.labelled 16 32 g0 9 false g135 m9 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g135 (m9 (some a.1)) (m9 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case9In)

private theorem at9Out : Universal (LeafStep.Child (edge g0) 9 true) 32 :=
  @LeafStep.labelled 16 32 g0 9 true g143 m9 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g143 (m9 (some a.1)) (m9 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case9Out)

private noncomputable def m10 : Option (Fin 16) → Fin 17 :=
  fun i => i.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get
private theorem at10In : Universal (LeafStep.Child (edge g0) 10 false) 32 :=
  @LeafStep.labelled 16 32 g0 10 false g151 m10 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g151 (m10 (some a.1)) (m10 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case10In)

private theorem at10Out : Universal (LeafStep.Child (edge g0) 10 true) 32 :=
  @LeafStep.labelled 16 32 g0 10 true g160 m10 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g160 (m10 (some a.1)) (m10 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case10Out)

private noncomputable def m11 : Option (Fin 16) → Fin 17 :=
  fun i => i.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15] : List (Fin 17)).get
private theorem at11In : Universal (LeafStep.Child (edge g0) 11 false) 32 :=
  @LeafStep.labelled 16 32 g0 11 false g151 m11 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g151 (m11 (some a.1)) (m11 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case10In)

private theorem at11Out : Universal (LeafStep.Child (edge g0) 11 true) 32 :=
  @LeafStep.labelled 16 32 g0 11 true g160 m11 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g160 (m11 (some a.1)) (m11 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case10Out)

private noncomputable def m12 : Option (Fin 16) → Fin 17 :=
  fun i => i.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11] : List (Fin 17)).get
private theorem at12In : Universal (LeafStep.Child (edge g0) 12 false) 32 :=
  @LeafStep.labelled 16 32 g0 12 false g121 m12 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g121 (m12 (some a.1)) (m12 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case8In)

private theorem at12Out : Universal (LeafStep.Child (edge g0) 12 true) 32 :=
  @LeafStep.labelled 16 32 g0 12 true g129 m12 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g129 (m12 (some a.1)) (m12 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case8Out)

private noncomputable def m13 : Option (Fin 16) → Fin 17 :=
  fun i => i.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11] : List (Fin 17)).get
private theorem at13In : Universal (LeafStep.Child (edge g0) 13 false) 32 :=
  @LeafStep.labelled 16 32 g0 13 false g135 m13 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g135 (m13 (some a.1)) (m13 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case9In)

private theorem at13Out : Universal (LeafStep.Child (edge g0) 13 true) 32 :=
  @LeafStep.labelled 16 32 g0 13 true g143 m13 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g143 (m13 (some a.1)) (m13 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case9Out)

private noncomputable def m14 : Option (Fin 16) → Fin 17 :=
  fun i => i.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11] : List (Fin 17)).get
private theorem at14In : Universal (LeafStep.Child (edge g0) 14 false) 32 :=
  @LeafStep.labelled 16 32 g0 14 false g151 m14 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g151 (m14 (some a.1)) (m14 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case10In)

private theorem at14Out : Universal (LeafStep.Child (edge g0) 14 true) 32 :=
  @LeafStep.labelled 16 32 g0 14 true g160 m14 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g160 (m14 (some a.1)) (m14 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case10Out)

private noncomputable def m15 : Option (Fin 16) → Fin 17 :=
  fun i => i.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 11, 10] : List (Fin 17)).get
private theorem at15In : Universal (LeafStep.Child (edge g0) 15 false) 32 :=
  @LeafStep.labelled 16 32 g0 15 false g151 m15 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g151 (m15 (some a.1)) (m15 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case10In)

private theorem at15Out : Universal (LeafStep.Child (edge g0) 15 true) 32 :=
  @LeafStep.labelled 16 32 g0 15 true g160 m15 (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp
      (show g0.all (fun a => decide (edge g160 (m15 (some a.1)) (m15 (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case10Out)

abbrev seed := g0
theorem all_children (p : Fin 16) (b : Bool) :
    Universal (LeafStep.Child (edge seed) p b) 32 := by
  intro V _ R ht N
  have h : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 ∨ p=15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases b
  · exact at0In R ht N
  · exact at0Out R ht N
  · exact at1In R ht N
  · exact at1Out R ht N
  · exact at2In R ht N
  · exact at2Out R ht N
  · exact at3In R ht N
  · exact at3Out R ht N
  · exact at4In R ht N
  · exact at4Out R ht N
  · exact at5In R ht N
  · exact at5Out R ht N
  · exact at6In R ht N
  · exact at6Out R ht N
  · exact at7In R ht N
  · exact at7Out R ht N
  · exact at8In R ht N
  · exact at8Out R ht N
  · exact at9In R ht N
  · exact at9Out R ht N
  · exact at10In R ht N
  · exact at10Out R ht N
  · exact at11In R ht N
  · exact at11Out R ht N
  · exact at12In R ht N
  · exact at12Out R ht N
  · exact at13In R ht N
  · exact at13Out R ht N
  · exact at14In R ht N
  · exact at14Out R ht N
  · exact at15In R ht N
  · exact at15Out R ht N

end SumnerLocal.ThreeArmBounds.Pivot.NearLeaf
