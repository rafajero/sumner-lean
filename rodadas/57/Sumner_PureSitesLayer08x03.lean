import Sumner_LeafCertificates
import Sumner_PureSites01
import Sumner_PureSitesLayer01x13
import Sumner_PureSitesLayer01x15
import Sumner_PureSitesLayer01x16
import Sumner_PureSitesLayer01x17
import Sumner_PureSitesLayer02x05
import Sumner_PureSitesLayer04x04
import Sumner_PureSitesLayer07x02
import Sumner_PureSitesLayer07x03

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg2567 : Universal (edge g2567) 26 :=
  combine_pieces g2567 g2568 g13 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    26 1 (by exact @boundg2568) (by exact @boundg13) (by decide) (by decide)

theorem boundg2570 : Universal (edge g2570) 28 :=
  LeafCertificates.relabel g2570 g2096 ([0, 1, 6, 7, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg2096) (by decide)

theorem boundg2574 : Universal (edge g2574) 28 :=
  LeafCertificates.relabel g2574 g2481 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg2481) (by decide)

theorem boundg2582 : Universal (edge g2582) 26 :=
  combine_pieces g2582 g2583 g13 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    26 1 (by exact @boundg2583) (by exact @boundg13) (by decide) (by decide)

def g2586p1 : Rule (edge g2586) :=
  labelled_rule g2586 g2588 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg2588) (by exact @boundg3) (by decide) (by decide)

def g2586p0 : Rule (edge g2586) :=
  labelled_rule g2586 g3 g2589 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg2589) (by decide) (by decide)

theorem boundg2593 : Universal (edge g2593) 10 :=
  by_window ([g2593p0, g2593p2] : List (Rule (edge g2593))).get 10 0 5 (by decide) (by decide)

theorem boundg2606 : Universal (edge g2606) 14 :=
  LeafCertificates.relabel g2606 g2447 ([0, 6, 5, 2, 1, 3, 4, 7, 8, 9, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg2447) (by decide)

noncomputable def site326495960v5 : LeafCertificates.Entry :=
  ⟨"c16-326495960",PortBatch.entry326495960.tree,5,false,3,LeafCertificates.tail PortBatch.entry326495960.tree 5 false g2609 22 3
    (by exact @PortBatch.case326495960) (by exact @boundg2609) (by decide) {5,1,6,7,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2616 : Universal (edge g2616) 28 :=
  LeafCertificates.relabel g2616 g2121 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 6, 7, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg2121) (by decide)

noncomputable def site326495960v12 : LeafCertificates.Entry :=
  ⟨"c16-326495960",PortBatch.entry326495960.tree,12,true,2,LeafCertificates.tail PortBatch.entry326495960.tree 12 true g2617 21 2
    (by exact @PortBatch.case326495960) (by exact @boundg2617) (by decide) {12,0,13,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2621 : Universal (edge g2621) 28 :=
  LeafCertificates.relabel g2621 g2499 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg2499) (by decide)

noncomputable def site327143148v1 : LeafCertificates.Entry :=
  ⟨"c16-327143148",PortBatch.entry327143148.tree,1,true,0,LeafCertificates.tail PortBatch.entry327143148.tree 1 true g2623 16 0
    (by exact @PortBatch.case327143148) (by exact @boundg2623) (by decide) {1,0,2,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2624 : Universal (edge g2624) 22 :=
  LeafCertificates.relabel g2624 g2309 ([2, 1, 11, 12, 13, 0, 10, 14, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg2309) (by decide)

theorem boundg2627 : Universal (edge g2627) 24 :=
  combine_pieces g2627 g2628 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2628) (by exact @boundg24) (by decide) (by decide)

theorem boundg2629 : Universal (edge g2629) 28 :=
  LeafCertificates.relabel g2629 g2106 ([1, 0, 11, 12, 13, 14, 9, 10, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg2106) (by decide)

theorem boundg2636 : Universal (edge g2636) 26 :=
  ScoreSeed.by_scores ([g2636p1, g2636p0, g2636p2] : List (Rule (edge g2636))).get 26 12 14 (by decide) (PortOrder.turn_middle (D:=edge g2636) (E:=edge g2637) (by decide) middle303 (by decide))

noncomputable def site329254634v7 : LeafCertificates.Entry :=
  ⟨"c16-329254634",PortBatch.entry329254634.tree,7,false,11,LeafCertificates.tail PortBatch.entry329254634.tree 7 false g2645 27 11
    (by exact @PortBatch.case329254634) (by exact @boundg2645) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254634v8 : LeafCertificates.Entry :=
  ⟨"c16-329254634",PortBatch.entry329254634.tree,8,false,11,LeafCertificates.tail PortBatch.entry329254634.tree 8 false g2645 27 11
    (by exact @PortBatch.case329254634) (by exact @boundg2645) (by decide) {8,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2661p0 : Rule (edge g2661) :=
  labelled_rule g2661 g24 g2664 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 8 (by exact @boundg24) (by exact @boundg2664) (by decide) (by decide)

noncomputable def site329254946v2 : LeafCertificates.Entry :=
  ⟨"c16-329254946",PortBatch.entry329254946.tree,2,false,0,LeafCertificates.tail PortBatch.entry329254946.tree 2 false g2672 20 0
    (by exact @PortBatch.case329254946) (by exact @boundg2672) (by decide) {2,1,3,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2676 : Universal (edge g2676) 28 :=
  by_window ([g2676p1] : List (Rule (edge g2676))).get 28 14 0 (by decide) (by decide)

theorem boundg2682 : Universal (edge g2682) 20 :=
  LeafCertificates.relabel g2682 g2672 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2672) (by decide)

noncomputable def site329255004v7 : LeafCertificates.Entry :=
  ⟨"c16-329255004",PortBatch.entry329255004.tree,7,true,10,LeafCertificates.tail PortBatch.entry329255004.tree 7 true g2691 26 10
    (by exact @PortBatch.case329255004) (by exact @boundg2691) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2705 : Universal (edge g2705) 12 :=
  by_window ([g2705p0, g2705p3] : List (Rule (edge g2705))).get 12 6 0 (by decide) (by decide)

theorem boundg2713 : Universal (edge g2713) 26 :=
  LeafCertificates.relabel g2713 g2691 ([1, 0, 8, 9, 10, 11, 12, 14, 13, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2691) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
