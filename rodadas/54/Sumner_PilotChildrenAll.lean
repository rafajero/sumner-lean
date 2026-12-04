import Sumner_PilotChildren29

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

private noncomputable def map0In (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get

private theorem at0In : Universal (LeafStep.Child (edge PortPilot.seed) 0 false) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 0 false g0 map0In (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g0 (map0In (some a.1)) (map0In (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case0In)

private noncomputable def map0Out (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get

private theorem at0Out : Universal (LeafStep.Child (edge PortPilot.seed) 0 true) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 0 true g141 map0Out (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g141 (map0Out (some a.1)) (map0Out (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case0Out)

private noncomputable def map1In (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get

private theorem at1In : Universal (LeafStep.Child (edge PortPilot.seed) 1 false) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 1 false g242 map1In (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g242 (map1In (some a.1)) (map1In (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case1In)

private noncomputable def map1Out (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get

private theorem at1Out : Universal (LeafStep.Child (edge PortPilot.seed) 1 true) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 1 true g331 map1Out (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g331 (map1Out (some a.1)) (map1Out (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case1Out)

private noncomputable def map2In (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get

private theorem at2In : Universal (LeafStep.Child (edge PortPilot.seed) 2 false) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 2 false g475 map2In (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g475 (map2In (some a.1)) (map2In (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case2In)

private noncomputable def map2Out (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get

private theorem at2Out : Universal (LeafStep.Child (edge PortPilot.seed) 2 true) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 2 true g598 map2Out (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g598 (map2Out (some a.1)) (map2Out (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case2Out)

private noncomputable def map3In (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get

private theorem at3In : Universal (LeafStep.Child (edge PortPilot.seed) 3 false) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 3 false g654 map3In (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g654 (map3In (some a.1)) (map3In (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case3In)

private noncomputable def map3Out (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get

private theorem at3Out : Universal (LeafStep.Child (edge PortPilot.seed) 3 true) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 3 true g683 map3Out (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g683 (map3Out (some a.1)) (map3Out (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case3Out)

private noncomputable def map4In (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get

private theorem at4In : Universal (LeafStep.Child (edge PortPilot.seed) 4 false) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 4 false g654 map4In (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g654 (map4In (some a.1)) (map4In (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case3In)

private noncomputable def map4Out (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get

private theorem at4Out : Universal (LeafStep.Child (edge PortPilot.seed) 4 true) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 4 true g683 map4Out (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g683 (map4Out (some a.1)) (map4Out (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case3Out)

private noncomputable def map5In (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get

private theorem at5In : Universal (LeafStep.Child (edge PortPilot.seed) 5 false) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 5 false g654 map5In (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g654 (map5In (some a.1)) (map5In (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case3In)

private noncomputable def map5Out (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get

private theorem at5Out : Universal (LeafStep.Child (edge PortPilot.seed) 5 true) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 5 true g683 map5Out (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g683 (map5Out (some a.1)) (map5Out (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case3Out)

private noncomputable def map6In (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get

private theorem at6In : Universal (LeafStep.Child (edge PortPilot.seed) 6 false) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 6 false g717 map6In (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g717 (map6In (some a.1)) (map6In (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case6In)

private noncomputable def map6Out (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get

private theorem at6Out : Universal (LeafStep.Child (edge PortPilot.seed) 6 true) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 6 true g771 map6Out (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g771 (map6Out (some a.1)) (map6Out (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case6Out)

private noncomputable def map7In (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get

private theorem at7In : Universal (LeafStep.Child (edge PortPilot.seed) 7 false) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 7 false g799 map7In (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g799 (map7In (some a.1)) (map7In (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case7In)

private noncomputable def map7Out (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get

private theorem at7Out : Universal (LeafStep.Child (edge PortPilot.seed) 7 true) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 7 true g863 map7Out (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g863 (map7Out (some a.1)) (map7Out (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case7Out)

private noncomputable def map8In (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3, 4, 5, 6, 7, 15] : List (Fin 17)).get

private theorem at8In : Universal (LeafStep.Child (edge PortPilot.seed) 8 false) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 8 false g242 map8In (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g242 (map8In (some a.1)) (map8In (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case1In)

private noncomputable def map8Out (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3, 4, 5, 6, 7, 15] : List (Fin 17)).get

private theorem at8Out : Universal (LeafStep.Child (edge PortPilot.seed) 8 true) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 8 true g331 map8Out (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g331 (map8Out (some a.1)) (map8Out (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case1Out)

private noncomputable def map9In (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3, 4, 5, 6, 7, 15] : List (Fin 17)).get

private theorem at9In : Universal (LeafStep.Child (edge PortPilot.seed) 9 false) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 9 false g475 map9In (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g475 (map9In (some a.1)) (map9In (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case2In)

private noncomputable def map9Out (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3, 4, 5, 6, 7, 15] : List (Fin 17)).get

private theorem at9Out : Universal (LeafStep.Child (edge PortPilot.seed) 9 true) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 9 true g598 map9Out (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g598 (map9Out (some a.1)) (map9Out (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case2Out)

private noncomputable def map10In (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3, 4, 5, 6, 7, 15] : List (Fin 17)).get

private theorem at10In : Universal (LeafStep.Child (edge PortPilot.seed) 10 false) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 10 false g654 map10In (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g654 (map10In (some a.1)) (map10In (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case3In)

private noncomputable def map10Out (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3, 4, 5, 6, 7, 15] : List (Fin 17)).get

private theorem at10Out : Universal (LeafStep.Child (edge PortPilot.seed) 10 true) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 10 true g683 map10Out (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g683 (map10Out (some a.1)) (map10Out (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case3Out)

private noncomputable def map11In (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 4, 3, 5, 6, 7, 15] : List (Fin 17)).get

private theorem at11In : Universal (LeafStep.Child (edge PortPilot.seed) 11 false) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 11 false g654 map11In (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g654 (map11In (some a.1)) (map11In (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case3In)

private noncomputable def map11Out (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 4, 3, 5, 6, 7, 15] : List (Fin 17)).get

private theorem at11Out : Universal (LeafStep.Child (edge PortPilot.seed) 11 true) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 11 true g683 map11Out (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g683 (map11Out (some a.1)) (map11Out (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case3Out)

private noncomputable def map12In (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 4, 5, 3, 6, 7, 15] : List (Fin 17)).get

private theorem at12In : Universal (LeafStep.Child (edge PortPilot.seed) 12 false) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 12 false g654 map12In (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g654 (map12In (some a.1)) (map12In (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case3In)

private noncomputable def map12Out (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 4, 5, 3, 6, 7, 15] : List (Fin 17)).get

private theorem at12Out : Universal (LeafStep.Child (edge PortPilot.seed) 12 true) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 12 true g683 map12Out (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g683 (map12Out (some a.1)) (map12Out (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case3Out)

private noncomputable def map13In (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3, 4, 5, 6, 7, 15] : List (Fin 17)).get

private theorem at13In : Universal (LeafStep.Child (edge PortPilot.seed) 13 false) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 13 false g717 map13In (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g717 (map13In (some a.1)) (map13In (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case6In)

private noncomputable def map13Out (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3, 4, 5, 6, 7, 15] : List (Fin 17)).get

private theorem at13Out : Universal (LeafStep.Child (edge PortPilot.seed) 13 true) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 13 true g771 map13Out (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g771 (map13Out (some a.1)) (map13Out (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case6Out)

private noncomputable def map14In (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3, 4, 5, 6, 7, 15] : List (Fin 17)).get

private theorem at14In : Universal (LeafStep.Child (edge PortPilot.seed) 14 false) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 14 false g799 map14In (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g799 (map14In (some a.1)) (map14In (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case7In)

private noncomputable def map14Out (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3, 4, 5, 6, 7, 15] : List (Fin 17)).get

private theorem at14Out : Universal (LeafStep.Child (edge PortPilot.seed) 14 true) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 14 true g863 map14Out (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g863 (map14Out (some a.1)) (map14Out (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case7Out)

private noncomputable def map15In (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get

private theorem at15In : Universal (LeafStep.Child (edge PortPilot.seed) 15 false) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 15 false g958 map15In (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g958 (map15In (some a.1)) (map15In (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case15In)

private noncomputable def map15Out (v : Option (Fin 16)) : Fin 17 :=
  v.elim 16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get

private theorem at15Out : Universal (LeafStep.Child (edge PortPilot.seed) 15 true) 32 :=
  @LeafStep.labelled 16 32 PortPilot.seed 15 true g1032 map15Out (by decide)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>
      decide (edge g1032 (map15Out (some a.1)) (map15Out (some a.2))))=true by decide) a ha))
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case15Out)

theorem all_children (p : Fin 16) (b : Bool) :
    Universal (LeafStep.Child (edge PortPilot.seed) p b) 32 := by
  intro V _ R ht room
  have h : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 ∨ p=15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases b
  · exact at0In R ht room
  · exact at0Out R ht room
  · exact at1In R ht room
  · exact at1Out R ht room
  · exact at2In R ht room
  · exact at2Out R ht room
  · exact at3In R ht room
  · exact at3Out R ht room
  · exact at4In R ht room
  · exact at4Out R ht room
  · exact at5In R ht room
  · exact at5Out R ht room
  · exact at6In R ht room
  · exact at6Out R ht room
  · exact at7In R ht room
  · exact at7Out R ht room
  · exact at8In R ht room
  · exact at8Out R ht room
  · exact at9In R ht room
  · exact at9Out R ht room
  · exact at10In R ht room
  · exact at10Out R ht room
  · exact at11In R ht room
  · exact at11Out R ht room
  · exact at12In R ht room
  · exact at12Out R ht room
  · exact at13In R ht room
  · exact at13Out R ht room
  · exact at14In R ht room
  · exact at14Out R ht room
  · exact at15In R ht room
  · exact at15Out R ht room

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
