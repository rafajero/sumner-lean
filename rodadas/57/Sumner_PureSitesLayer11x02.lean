import Sumner_LeafCertificates
import Sumner_PureSites01
import Sumner_PureSitesLayer01x16
import Sumner_PureSitesLayer01x17
import Sumner_PureSitesLayer03x04
import Sumner_PureSitesLayer03x05
import Sumner_PureSitesLayer04x04
import Sumner_PureSitesLayer10x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg2530 : Universal (edge g2530) 9 :=
  combine_pieces g2530 g2531 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    8 1 (by exact @boundg2531) (by exact @boundg13) (by decide) (by decide)

theorem boundg2536 : Universal (edge g2536) 26 :=
  LeafCertificates.relabel g2536 g2514 ([0, 1, 6, 7, 8, 9, 10, 2, 3, 4, 5, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg2514) (by decide)

theorem boundg2540 : Universal (edge g2540) 20 :=
  by_window ([g2540p2, g2540p5] : List (Rule (edge g2540))).get 20 0 10 (by decide) (by decide)

def g2549p5 : Rule (edge g2549) :=
  labelled_rule g2549 g3 g2531 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg2531) (by decide) (by decide)

def g2551p3 : Rule (edge g2551) :=
  labelled_rule g2551 g3 g2552 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg3) (by exact @boundg2552) (by decide) (by decide)

def g2553p5 : Rule (edge g2553) :=
  labelled_rule g2553 g2522 g2552 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @boundg2522) (by exact @boundg2552) (by decide) (by decide)

def g2555p4 : Rule (edge g2555) :=
  labelled_rule g2555 g3 g2559 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg3) (by exact @boundg2559) (by decide) (by decide)

noncomputable def site326495930v9 : LeafCertificates.Entry :=
  ⟨"c16-326495930",PortBatch.entry326495930.tree,9,true,7,LeafCertificates.tail PortBatch.entry326495930.tree 9 true g2575 24 7
    (by exact @PortBatch.case326495930) (by exact @boundg2575) (by decide) {9,0,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2591 : Universal (edge g2591) 21 :=
  PortOrder.by_crossing ([g2591p8] : List (Rule (edge g2591))).get ([a139] : List (PortOrder.Rule (edge g2591))).get 21 10 (by decide) (by decide) (by decide)

noncomputable def site326495956v11 : LeafCertificates.Entry :=
  ⟨"c16-326495956",PortBatch.entry326495956.tree,11,false,11,LeafCertificates.tail PortBatch.entry326495956.tree 11 false g2599 27 11
    (by exact @PortBatch.case326495956) (by exact @boundg2599) (by decide) {11,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site326495960v4 : LeafCertificates.Entry :=
  ⟨"c16-326495960",PortBatch.entry326495960.tree,4,true,11,LeafCertificates.tail PortBatch.entry326495960.tree 4 true g2604 27 11
    (by exact @PortBatch.case326495960) (by exact @boundg2604) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2625 : Universal (edge g2625) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2625))).get ([a142] : List (PortOrder.Rule (edge g2625))).get 28 14 (by decide) (by decide) (by decide)

def g2656p2 : Rule (edge g2656) :=
  labelled_rule g2656 g3 g2660 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg2660) (by decide) (by decide)

def g2700p2 : Rule (edge g2700) :=
  labelled_rule g2700 g2702 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 0 (by exact @boundg2702) (by exact @boundg3) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
