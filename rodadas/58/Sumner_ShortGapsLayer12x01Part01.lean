import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer04x01
import Sumner_ShortGapsLayer05x01
import Sumner_ShortGapsLayer11x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem gap025938378v1n1 : Universal (LeafTransfer.Add (edge PortBatch.entry025938378.tree) 1 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry025938378.tree 1 false g84 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed025938378v1n1) (by decide)

theorem gap025938378v6n1 : Universal (LeafTransfer.Add (edge PortBatch.entry025938378.tree) 6 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry025938378.tree 6 false g84 (Sum.elim ([0, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed025938378v1n1) (by decide)

theorem gap025938378v11n1 : Universal (LeafTransfer.Add (edge PortBatch.entry025938378.tree) 11 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry025938378.tree 11 false g84 (Sum.elim ([0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 1, 2, 3, 4, 5]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed025938378v1n1) (by decide)

theorem gap117865175v1n1 : Universal (LeafTransfer.Add (edge PortBatch.entry117865175.tree) 1 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry117865175.tree 1 false g103 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed117865175v1n1) (by decide)

theorem gap124415525v11n1 : Universal (LeafTransfer.Add (edge PortBatch.entry124415525.tree) 11 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry124415525.tree 11 false g138 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed124415525v11n1) (by decide)

def g151p1 : Rule (edge g151) :=
  labelled_rule g151 g1 g152 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg1) (by exact @boundg152) (by decide) (by decide)

theorem fixed125393888v6n1 : Universal (edge g170) 32 :=
  PortOrder.by_crossing ([g170p2] : List (Rule (edge g170))).get ([a29] : List (PortOrder.Rule (edge g170))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed125393888v6n2 : Universal (edge g178) 34 :=
  PortOrder.by_crossing ([g178p2] : List (Rule (edge g178))).get ([a30] : List (PortOrder.Rule (edge g178))).get 34 17 (by decide) (by decide) (by decide)

theorem boundg223 : Universal (edge g223) 24 :=
  combine_pieces g223 g224 g23 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @boundg224) (by exact @boundg23) (by decide) (by decide)

theorem boundg232 : Universal (edge g232) 24 :=
  combine_pieces g232 g233 g23 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 2 (by exact @boundg233) (by exact @boundg23) (by decide) (by decide)

theorem gap125432633v6n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125432633.tree) 6 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125432633.tree 6 false g270 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125432633v6n1) (by decide)

theorem fixed125432633v6n2 : Universal (edge g282) 34 :=
  PortOrder.by_crossing ([g282p1] : List (Rule (edge g282))).get ([a48] : List (PortOrder.Rule (edge g282))).get 34 17 (by decide) (by decide) (by decide)

theorem fixed215010824v2n1 : Universal (edge g329) 32 :=
  ScoreSeed.by_scores ([g329p1, g329p0] : List (Rule (edge g329))).get 32 15 17 (by decide) middle21

theorem boundg352 : Universal (edge g352) 19 :=
  combine_pieces g352 g353 g337 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10]).get
    16 8 (by exact @boundg353) (by exact @boundg337) (by decide) (by decide)

theorem gap215330812v3n2 : Universal (LeafTransfer.Add (edge PortBatch.entry215330812.tree) 3 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry215330812.tree 3 false g438 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215330812v3n2) (by decide)

theorem gap215330815v3n2 : Universal (LeafTransfer.Add (edge PortBatch.entry215330815.tree) 3 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry215330815.tree 3 false g459 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215330815v3n2) (by decide)

theorem fixed224619413v2n2 : Universal (edge g467) 34 :=
  PortOrder.by_crossing ([g467p0] : List (Rule (edge g467))).get ([a75] : List (PortOrder.Rule (edge g467))).get 34 17 (by decide) (by decide) (by decide)

theorem fixed224619416v2n2 : Universal (edge g475) 34 :=
  PortOrder.by_crossing ([g475p0] : List (Rule (edge g475))).get ([a77] : List (PortOrder.Rule (edge g475))).get 34 17 (by decide) (by decide) (by decide)

theorem fixed224681309v2n2 : Universal (edge g482) 34 :=
  PortOrder.by_crossing ([g482p0] : List (Rule (edge g482))).get ([a79] : List (PortOrder.Rule (edge g482))).get 34 17 (by decide) (by decide) (by decide)

theorem gap224681309v12n2 : Universal (LeafTransfer.Add (edge PortBatch.entry224681309.tree) 12 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry224681309.tree 12 false g489 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed224681309v12n2) (by decide)

def g497p0 : Rule (edge g497) :=
  labelled_rule g497 g498 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg498) (by exact @boundg1) (by decide) (by decide)

theorem gap224681313v12n2 : Universal (LeafTransfer.Add (edge PortBatch.entry224681313.tree) 12 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry224681313.tree 12 false g504 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed224681313v12n2) (by decide)

theorem fixed303733016v4n2 : Universal (edge g540) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g540))).get ([a92] : List (PortOrder.Rule (edge g540))).get 34 17 (by decide) (by decide) (by decide)

theorem fixed303733019v4n2 : Universal (edge g553) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g553))).get ([a98] : List (PortOrder.Rule (edge g553))).get 34 17 (by decide) (by decide) (by decide)

theorem gap313765118v3n2 : Universal (LeafTransfer.Add (edge PortBatch.entry313765118.tree) 3 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry313765118.tree 3 false g564 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed313765118v3n2) (by decide)

theorem gap313765118v7n2 : Universal (LeafTransfer.Add (edge PortBatch.entry313765118.tree) 7 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry313765118.tree 7 false g564 (Sum.elim ([0, 1, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed313765118v3n2) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
