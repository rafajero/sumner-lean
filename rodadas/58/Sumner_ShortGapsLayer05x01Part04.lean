import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer04x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg447 : Universal (edge g447) 16 :=
  ScoreSeed.by_scores ([g447p1, g447p2] : List (Rule (edge g447))).get 16 7 8 (by decide) middle33

theorem fixed215330815v2n1 : Universal (edge g453) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g453))).get ([a70] : List (PortOrder.Rule (edge g453))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed215330815v2n2 : Universal (edge g455) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g455))).get ([a71] : List (PortOrder.Rule (edge g455))).get 34 17 (by decide) (by decide) (by decide)

theorem boundg486 : Universal (edge g486) 14 :=
  by_window ([g486p4, g486p1] : List (Rule (edge g486))).get 14 0 7 (by decide) (by decide)

def g501p2 : Rule (edge g501) :=
  labelled_rule g501 g1 g503 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg503) (by decide) (by decide)

theorem boundg509 : Universal (edge g509) 15 :=
  combine_pieces g509 g510 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    15 6 (by exact @boundg510) (by exact @boundg43) (by decide) (by decide)

theorem gap303733016v0n2 : Universal (LeafTransfer.Add (edge PortBatch.entry303733016.tree) 0 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry303733016.tree 0 false g513 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed303733016v0n2) (by decide)

theorem boundg521 : Universal (edge g521) 15 :=
  ScoreSeed.by_scores ([g521p2, g521p3] : List (Rule (edge g521))).get 15 6 7 (by decide) middle36

theorem boundg527 : Universal (edge g527) 14 :=
  ScoreSeed.by_scores ([g527p4, g527p3, g527p1] : List (Rule (edge g527))).get 14 6 7 (by decide) middle37

theorem boundg533 : Universal (edge g533) 15 :=
  ScoreSeed.by_scores ([g533p4, g533p3, g533p1] : List (Rule (edge g533))).get 15 7 8 (by decide) middle38

theorem boundg544 : Universal (edge g544) 15 :=
  combine_pieces g544 g510 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    15 6 (by exact @boundg510) (by exact @boundg69) (by decide) (by decide)

theorem boundg559 : Universal (edge g559) 16 :=
  by_window ([g559p1, g559p5] : List (Rule (edge g559))).get 16 0 8 (by decide) (by decide)

theorem boundg574 : Universal (edge g574) 13 :=
  ScoreSeed.by_scores ([g574p2, g574p0] : List (Rule (edge g574))).get 13 6 7 (by decide) middle39

def g590p1 : Rule (edge g590) :=
  labelled_rule g590 g592 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 0 (by exact @boundg592) (by exact @boundg1) (by decide) (by decide)

theorem boundg600 : Universal (edge g600) 15 :=
  LeafCertificates.relabel g600 g510 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg510) (by decide)

theorem fixed314065084v1n2 : Universal (edge g601) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g601))).get ([a110] : List (PortOrder.Rule (edge g601))).get 34 17 (by decide) (by decide) (by decide)

theorem boundg660 : Universal (edge g660) 15 :=
  LeafCertificates.relabel g660 g419 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg419) (by decide)

theorem fixed314131412v10n1 : Universal (edge g677) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g677))).get ([a128] : List (PortOrder.Rule (edge g677))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed314131412v10n2 : Universal (edge g680) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g680))).get ([a129] : List (PortOrder.Rule (edge g680))).get 34 17 (by decide) (by decide) (by decide)

theorem boundg698 : Universal (edge g698) 18 :=
  ScoreSeed.by_scores ([g698p0, g698p5] : List (Rule (edge g698))).get 18 8 9 (by decide) middle43

theorem fixed324186650v13n1 : Universal (edge g719) 32 :=
  by_window ([g719p12, g719p0] : List (Rule (edge g719))).get 32 0 16 (by decide) (by decide)

theorem fixed324186650v13n2 : Universal (edge g725) 34 :=
  by_window ([g725p12, g725p0] : List (Rule (edge g725))).get 34 0 16 (by decide) (by decide)

def g732p1 : Rule (edge g732) :=
  labelled_rule g732 g733 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg733) (by exact @boundg1) (by decide) (by decide)

theorem fixed326495960v12n1 : Universal (edge g740) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g740))).get ([a148] : List (PortOrder.Rule (edge g740))).get 32 16 (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
