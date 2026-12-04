import Sumner_LeafCertificates
import Sumner_PureSites01
import Sumner_PureSitesLayer01x01
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x03
import Sumner_PureSitesLayer01x04
import Sumner_PureSitesLayer01x05
import Sumner_PureSitesLayer01x06
import Sumner_PureSitesLayer01x07
import Sumner_PureSitesLayer01x15
import Sumner_PureSitesLayer01x16
import Sumner_PureSitesLayer01x17
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer03x02
import Sumner_PureSitesLayer04x01
import Sumner_PureSitesLayer04x02
import Sumner_PureSitesLayer06x01
import Sumner_PureSitesLayer12x01
import Sumner_PureSitesLayer13x01
import Sumner_PureSitesLayer15x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def site028385212v10 : LeafCertificates.Entry :=
  ⟨"c16-028385212",PortBatch.entry028385212.tree,10,true,9,LeafCertificates.tail PortBatch.entry028385212.tree 10 true g410 25 9
    (by exact @PortBatch.case028385212) (by exact @boundg410) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g470p3 : Rule (edge g470) :=
  labelled_rule g470 g473 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg473) (by exact @boundg3) (by decide) (by decide)

noncomputable def site028385220v15 : LeafCertificates.Entry :=
  ⟨"c16-028385220",PortBatch.entry028385220.tree,15,false,7,LeafCertificates.tail PortBatch.entry028385220.tree 15 false g529 23 7
    (by exact @PortBatch.case028385220) (by exact @boundg529) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g573p3 : Rule (edge g573) :=
  labelled_rule g573 g575 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 0 (by exact @boundg575) (by exact @boundg3) (by decide) (by decide)

theorem boundg597 : Universal (edge g597) 20 :=
  ScoreSeed.by_scores ([g597p0, g597p1, g597p3, g597p5] : List (Rule (edge g597))).get 20 8 11 (by decide) middle84

noncomputable def site028385228v14 : LeafCertificates.Entry :=
  ⟨"c16-028385228",PortBatch.entry028385228.tree,14,true,7,LeafCertificates.tail PortBatch.entry028385228.tree 14 true g684 23 7
    (by exact @PortBatch.case028385228) (by exact @boundg684) (by decide) {14,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg710 : Universal (edge g710) 23 :=
  ScoreSeed.by_scores ([g710p2, g710p1, g710p10, g710p7] : List (Rule (edge g710))).get 23 8 12 (by decide) middle106

def g732p3 : Rule (edge g732) :=
  labelled_rule g732 g735 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg735) (by exact @boundg3) (by decide) (by decide)

def g732p5 : Rule (edge g732) :=
  labelled_rule g732 g3 g575 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 23 (by exact @boundg3) (by exact @boundg575) (by decide) (by decide)

noncomputable def site028385236v7 : LeafCertificates.Entry :=
  ⟨"c16-028385236",PortBatch.entry028385236.tree,7,true,8,LeafCertificates.tail PortBatch.entry028385236.tree 7 true g782 24 8
    (by exact @PortBatch.case028385236) (by exact @boundg782) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg814 : Universal (edge g814) 24 :=
  LeafCertificates.relabel g814 g782 ([0, 7, 8, 9, 10, 11, 12, 13, 1, 2, 3, 4, 5, 6, 14]).get false (by decide) (by decide) (by exact @boundg782) (by decide)

def g836p3 : Rule (edge g836) :=
  labelled_rule g836 g3 g840 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg3) (by exact @boundg840) (by decide) (by decide)

theorem boundg932 : Universal (edge g932) 18 :=
  ScoreSeed.by_scores ([g932p0, g932p1, g932p3] : List (Rule (edge g932))).get 18 6 9 (by decide) middle151

theorem boundg981 : Universal (edge g981) 20 :=
  ScoreSeed.by_scores ([g981p0, g981p1, g981p3, g981p5] : List (Rule (edge g981))).get 20 8 10 (by decide) middle161

noncomputable def site028388366v3 : LeafCertificates.Entry :=
  ⟨"c16-028388366",PortBatch.entry028388366.tree,3,false,8,LeafCertificates.tail PortBatch.entry028388366.tree 3 false g1018 24 8
    (by exact @PortBatch.case028388366) (by exact @boundg1018) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388366v4 : LeafCertificates.Entry :=
  ⟨"c16-028388366",PortBatch.entry028388366.tree,4,false,8,LeafCertificates.tail PortBatch.entry028388366.tree 4 false g1018 24 8
    (by exact @PortBatch.case028388366) (by exact @boundg1018) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388366v5 : LeafCertificates.Entry :=
  ⟨"c16-028388366",PortBatch.entry028388366.tree,5,false,8,LeafCertificates.tail PortBatch.entry028388366.tree 5 false g1018 24 8
    (by exact @PortBatch.case028388366) (by exact @boundg1018) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388366v6 : LeafCertificates.Entry :=
  ⟨"c16-028388366",PortBatch.entry028388366.tree,6,false,8,LeafCertificates.tail PortBatch.entry028388366.tree 6 false g1018 24 8
    (by exact @PortBatch.case028388366) (by exact @boundg1018) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388368v3 : LeafCertificates.Entry :=
  ⟨"c16-028388368",PortBatch.entry028388368.tree,3,false,10,LeafCertificates.tail PortBatch.entry028388368.tree 3 false g1165 26 10
    (by exact @PortBatch.case028388368) (by exact @boundg1165) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388368v4 : LeafCertificates.Entry :=
  ⟨"c16-028388368",PortBatch.entry028388368.tree,4,false,10,LeafCertificates.tail PortBatch.entry028388368.tree 4 false g1165 26 10
    (by exact @PortBatch.case028388368) (by exact @boundg1165) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388368v5 : LeafCertificates.Entry :=
  ⟨"c16-028388368",PortBatch.entry028388368.tree,5,false,10,LeafCertificates.tail PortBatch.entry028388368.tree 5 false g1165 26 10
    (by exact @PortBatch.case028388368) (by exact @boundg1165) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388368v6 : LeafCertificates.Entry :=
  ⟨"c16-028388368",PortBatch.entry028388368.tree,6,false,10,LeafCertificates.tail PortBatch.entry028388368.tree 6 false g1165 26 10
    (by exact @PortBatch.case028388368) (by exact @boundg1165) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388368v9 : LeafCertificates.Entry :=
  ⟨"c16-028388368",PortBatch.entry028388368.tree,9,true,0,LeafCertificates.tail PortBatch.entry028388368.tree 9 true g1197 17 0
    (by exact @PortBatch.case028388368) (by exact @boundg1197) (by decide) {9,8,10,11,12,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1202p9 : Rule (edge g1202) :=
  labelled_rule g1202 g1204 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg1204) (by exact @boundg3) (by decide) (by decide)

def g1202p3 : Rule (edge g1202) :=
  labelled_rule g1202 g3 g1221 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 25 (by exact @boundg3) (by exact @boundg1221) (by decide) (by decide)

noncomputable def site318015378v8 : LeafCertificates.Entry :=
  ⟨"c16-318015378",PortBatch.entry318015378.tree,8,false,6,LeafCertificates.tail PortBatch.entry318015378.tree 8 false g2374 24 6
    (by exact @PortBatch.case318015378) (by exact @boundg2374) (by decide) {8,7,9,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site324186650v5 : LeafCertificates.Entry :=
  ⟨"c16-324186650",PortBatch.entry324186650.tree,5,false,8,LeafCertificates.tail PortBatch.entry324186650.tree 5 false g2525 24 8
    (by exact @PortBatch.case324186650) (by exact @boundg2525) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site324186650v6 : LeafCertificates.Entry :=
  ⟨"c16-324186650",PortBatch.entry324186650.tree,6,false,8,LeafCertificates.tail PortBatch.entry324186650.tree 6 false g2525 24 8
    (by exact @PortBatch.case324186650) (by exact @boundg2525) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2537 : Universal (edge g2537) 24 :=
  LeafCertificates.relabel g2537 g2525 ([0, 1, 6, 7, 8, 9, 10, 2, 3, 4, 5, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg2525) (by decide)

theorem boundg2548 : Universal (edge g2548) 24 :=
  by_window ([g2548p2, g2548p4] : List (Rule (edge g2548))).get 24 0 12 (by decide) (by decide)

noncomputable def site329255004v8 : LeafCertificates.Entry :=
  ⟨"c16-329255004",PortBatch.entry329255004.tree,8,false,10,LeafCertificates.tail PortBatch.entry329255004.tree 8 false g2695 26 10
    (by exact @PortBatch.case329255004) (by exact @boundg2695) (by decide) {8,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2712 : Universal (edge g2712) 26 :=
  LeafCertificates.relabel g2712 g2695 ([1, 0, 8, 9, 10, 11, 12, 14, 13, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2695) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
