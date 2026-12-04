import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer05x01
import Sumner_ShortGapsLayer06x01
import Sumner_ShortGapsLayer08x01
import Sumner_ShortGapsLayer10x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem gap016043136v3n2 : Universal (LeafTransfer.Add (edge PortBatch.entry016043136.tree) 3 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry016043136.tree 3 false g61 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed016043136v3n2) (by decide)

theorem gap016043139v3n2 : Universal (LeafTransfer.Add (edge PortBatch.entry016043139.tree) 3 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry016043139.tree 3 false g82 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed016043139v3n2) (by decide)

theorem fixed025938378v1n1 : Universal (edge g84) 32 :=
  PortOrder.by_crossing ([g84p3] : List (Rule (edge g84))).get ([a14] : List (PortOrder.Rule (edge g84))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed117865175v1n1 : Universal (edge g103) 32 :=
  ScoreSeed.by_scores ([g103p0, g103p1, g103p3] : List (Rule (edge g103))).get 32 14 18 (by decide) middle7

theorem fixed124415525v11n1 : Universal (edge g138) 32 :=
  PortOrder.by_crossing ([g138p1] : List (Rule (edge g138))).get ([a23] : List (PortOrder.Rule (edge g138))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg152 : Universal (edge g152) 20 :=
  combine_pieces g152 g153 g69 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 6 (by exact @boundg153) (by exact @boundg69) (by decide) (by decide)

def g170p2 : Rule (edge g170) :=
  labelled_rule g170 g1 g171 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg1) (by exact @boundg171) (by decide) (by decide)

def g178p2 : Rule (edge g178) :=
  labelled_rule g178 g1 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 23 (by exact @boundg1) (by exact @boundg179) (by decide) (by decide)

theorem boundg224 : Universal (edge g224) 24 :=
  ScoreSeed.by_scores ([g224p0, g224p8] : List (Rule (edge g224))).get 24 11 12 (by decide) middle16

theorem boundg233 : Universal (edge g233) 24 :=
  ScoreSeed.by_scores ([g233p0, g233p8, g233p3] : List (Rule (edge g233))).get 24 10 12 (by decide) (PortOrder.turn_middle (D:=edge g233) (E:=edge g234) (by decide) middle18 (by decide))

theorem fixed125432633v6n1 : Universal (edge g270) 32 :=
  PortOrder.by_crossing ([g270p1] : List (Rule (edge g270))).get ([a47] : List (PortOrder.Rule (edge g270))).get 32 16 (by decide) (by decide) (by decide)

def g282p1 : Rule (edge g282) :=
  labelled_rule g282 g1 g283 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg1) (by exact @boundg283) (by decide) (by decide)

theorem gap206683162v0n1 : Universal (LeafTransfer.Add (edge PortBatch.entry206683162.tree) 0 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry206683162.tree 0 true g299 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed206683162v0n1) (by decide)

theorem gap206683162v0n2 : Universal (LeafTransfer.Add (edge PortBatch.entry206683162.tree) 0 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry206683162.tree 0 true g310 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed206683162v0n2) (by decide)

def g329p0 : Rule (edge g329) :=
  labelled_rule g329 g1 g335 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg335) (by decide) (by decide)

theorem boundg353 : Universal (edge g353) 16 :=
  by_window ([g353p1, g353p3] : List (Rule (edge g353))).get 16 0 8 (by decide) (by decide)

theorem gap215010824v3n2 : Universal (LeafTransfer.Add (edge PortBatch.entry215010824.tree) 3 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry215010824.tree 3 true g367 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215010824v3n2) (by decide)

theorem fixed215330812v3n2 : Universal (edge g438) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g438))).get ([a67] : List (PortOrder.Rule (edge g438))).get 34 17 (by decide) (by decide) (by decide)

theorem fixed215330815v3n2 : Universal (edge g459) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g459))).get ([a73] : List (PortOrder.Rule (edge g459))).get 34 17 (by decide) (by decide) (by decide)

def g467p0 : Rule (edge g467) :=
  labelled_rule g467 g468 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg468) (by exact @boundg1) (by decide) (by decide)

def g475p0 : Rule (edge g475) :=
  labelled_rule g475 g476 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg476) (by exact @boundg1) (by decide) (by decide)

def g482p0 : Rule (edge g482) :=
  labelled_rule g482 g483 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg483) (by exact @boundg1) (by decide) (by decide)

theorem fixed224681309v12n2 : Universal (edge g489) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g489))).get ([a81] : List (PortOrder.Rule (edge g489))).get 34 17 (by decide) (by decide) (by decide)

theorem gap224681313v2n1 : Universal (LeafTransfer.Add (edge PortBatch.entry224681313.tree) 2 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry224681313.tree 2 true g493 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed224681313v2n1) (by decide)

theorem boundg498 : Universal (edge g498) 18 :=
  LeafCertificates.relabel g498 g476 ([0, 1, 2, 3, 4, 5, 6, 7, 13, 12, 14, 9, 8, 10, 11, 15, 16]).get false (by decide) (by decide) (by exact @boundg476) (by decide)

theorem fixed224681313v12n2 : Universal (edge g504) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g504))).get ([a85] : List (PortOrder.Rule (edge g504))).get 34 17 (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
