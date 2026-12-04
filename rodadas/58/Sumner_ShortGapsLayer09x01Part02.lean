import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer04x01
import Sumner_ShortGapsLayer05x01
import Sumner_ShortGapsLayer06x01
import Sumner_ShortGapsLayer08x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg284 : Universal (edge g284) 20 :=
  by_window ([g284p1, g284p3] : List (Rule (edge g284))).get 20 0 10 (by decide) (by decide)

def g299p2 : Rule (edge g299) :=
  labelled_rule g299 g300 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg300) (by exact @boundg1) (by decide) (by decide)

def g310p2 : Rule (edge g310) :=
  labelled_rule g310 g311 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @boundg311) (by exact @boundg1) (by decide) (by decide)

theorem fixed206683162v2n2 : Universal (edge g320) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g320))).get ([a55] : List (PortOrder.Rule (edge g320))).get 34 17 (by decide) (by decide) (by decide)

theorem boundg336 : Universal (edge g336) 16 :=
  by_window ([g336p1, g336p3] : List (Rule (edge g336))).get 16 0 8 (by decide) (by decide)

theorem boundg354 : Universal (edge g354) 14 :=
  by_window ([g354p1, g354p3] : List (Rule (edge g354))).get 14 0 7 (by decide) (by decide)

theorem gap215010824v3n1 : Universal (LeafTransfer.Add (edge PortBatch.entry215010824.tree) 3 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry215010824.tree 3 true g359 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215010824v3n1) (by decide)

def g367p0 : Rule (edge g367) :=
  labelled_rule g367 g1 g371 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg1) (by exact @boundg371) (by decide) (by decide)

theorem gap215010824v11n1 : Universal (LeafTransfer.Add (edge PortBatch.entry215010824.tree) 11 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry215010824.tree 11 false g389 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215010824v11n1) (by decide)

theorem gap215011848v11n1 : Universal (LeafTransfer.Add (edge PortBatch.entry215011848.tree) 11 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry215011848.tree 11 false g400 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215011848v11n1) (by decide)

theorem gap215330812v3n1 : Universal (LeafTransfer.Add (edge PortBatch.entry215330812.tree) 3 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry215330812.tree 3 false g433 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215330812v3n1) (by decide)

theorem boundg439 : Universal (edge g439) 16 :=
  combine_pieces g439 g440 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    14 6 (by exact @boundg440) (by exact @boundg43) (by decide) (by decide)

theorem gap215330815v0n2 : Universal (LeafTransfer.Add (edge PortBatch.entry215330815.tree) 0 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry215330815.tree 0 true g445 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215330815v0n2) (by decide)

theorem gap215330815v3n1 : Universal (LeafTransfer.Add (edge PortBatch.entry215330815.tree) 3 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry215330815.tree 3 false g457 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215330815v3n1) (by decide)

theorem boundg460 : Universal (edge g460) 16 :=
  combine_pieces g460 g440 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    14 6 (by exact @boundg440) (by exact @boundg69) (by decide) (by decide)

theorem fixed224619413v2n1 : Universal (edge g461) 32 :=
  PortOrder.by_crossing ([g461p0] : List (Rule (edge g461))).get ([a74] : List (PortOrder.Rule (edge g461))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg469 : Universal (edge g469) 14 :=
  LeafCertificates.relabel g469 g440 ([2, 3, 4, 5, 6, 1, 0, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg440) (by decide)

theorem fixed224619416v2n1 : Universal (edge g470) 32 :=
  PortOrder.by_crossing ([g470p0] : List (Rule (edge g470))).get ([a76] : List (PortOrder.Rule (edge g470))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed224681309v2n1 : Universal (edge g477) 32 :=
  PortOrder.by_crossing ([g477p0] : List (Rule (edge g477))).get ([a78] : List (PortOrder.Rule (edge g477))).get 32 16 (by decide) (by decide) (by decide)

theorem gap224681309v12n1 : Universal (LeafTransfer.Add (edge PortBatch.entry224681309.tree) 12 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry224681309.tree 12 false g484 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed224681309v12n1) (by decide)

theorem boundg490 : Universal (edge g490) 14 :=
  combine_pieces g490 g491 g29 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg491) (by exact @boundg29) (by decide) (by decide)

def g493p0 : Rule (edge g493) :=
  labelled_rule g493 g494 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg494) (by exact @boundg1) (by decide) (by decide)

theorem fixed224681313v12n1 : Universal (edge g499) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g499))).get ([a84] : List (PortOrder.Rule (edge g499))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg505 : Universal (edge g505) 14 :=
  combine_pieces g505 g506 g29 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg506) (by exact @boundg29) (by decide) (by decide)

theorem gap303733016v1n1 : Universal (LeafTransfer.Add (edge PortBatch.entry303733016.tree) 1 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry303733016.tree 1 true g519 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed303733016v1n1) (by decide)

theorem gap303733016v3n1 : Universal (LeafTransfer.Add (edge PortBatch.entry303733016.tree) 3 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry303733016.tree 3 true g525 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed303733016v3n1) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
