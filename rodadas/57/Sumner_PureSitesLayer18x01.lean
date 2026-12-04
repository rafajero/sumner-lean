import Sumner_LeafCertificates
import Sumner_PureSites01
import Sumner_PureSitesLayer01x01
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x03
import Sumner_PureSitesLayer01x04
import Sumner_PureSitesLayer01x05
import Sumner_PureSitesLayer01x06
import Sumner_PureSitesLayer01x16
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer03x01
import Sumner_PureSitesLayer04x01
import Sumner_PureSitesLayer04x02
import Sumner_PureSitesLayer06x01
import Sumner_PureSitesLayer14x01
import Sumner_PureSitesLayer15x01
import Sumner_PureSitesLayer17x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g467p3 : Rule (edge g467) :=
  labelled_rule g467 g470 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg470) (by exact @boundg3) (by decide) (by decide)

theorem boundg594 : Universal (edge g594) 21 :=
  ScoreSeed.by_scores ([g594p2, g594p1, g594p3, g594p10] : List (Rule (edge g594))).get 21 8 11 (by decide) middle83

noncomputable def site028385229v10 : LeafCertificates.Entry :=
  ⟨"c16-028385229",PortBatch.entry028385229.tree,10,true,8,LeafCertificates.tail PortBatch.entry028385229.tree 10 true g732 24 8
    (by exact @PortBatch.case028385229) (by exact @boundg732) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387620v10 : LeafCertificates.Entry :=
  ⟨"c16-028387620",PortBatch.entry028387620.tree,10,true,8,LeafCertificates.tail PortBatch.entry028387620.tree 10 true g836 24 8
    (by exact @PortBatch.case028387620) (by exact @boundg836) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387620v11 : LeafCertificates.Entry :=
  ⟨"c16-028387620",PortBatch.entry028387620.tree,11,true,8,LeafCertificates.tail PortBatch.entry028387620.tree 11 true g836 24 8
    (by exact @PortBatch.case028387620) (by exact @boundg836) (by decide) {11,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387620v12 : LeafCertificates.Entry :=
  ⟨"c16-028387620",PortBatch.entry028387620.tree,12,true,8,LeafCertificates.tail PortBatch.entry028387620.tree 12 true g836 24 8
    (by exact @PortBatch.case028387620) (by exact @boundg836) (by decide) {12,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg917 : Universal (edge g917) 20 :=
  ScoreSeed.by_scores ([g917p0, g917p1, g917p3, g917p5] : List (Rule (edge g917))).get 20 8 10 (by decide) middle150

noncomputable def site028387621v12 : LeafCertificates.Entry :=
  ⟨"c16-028387621",PortBatch.entry028387621.tree,12,false,8,LeafCertificates.tail PortBatch.entry028387621.tree 12 false g836 24 8
    (by exact @PortBatch.case028387621) (by exact @boundg836) (by decide) {12,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387621v13 : LeafCertificates.Entry :=
  ⟨"c16-028387621",PortBatch.entry028387621.tree,13,false,8,LeafCertificates.tail PortBatch.entry028387621.tree 13 false g836 24 8
    (by exact @PortBatch.case028387621) (by exact @boundg836) (by decide) {13,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg977 : Universal (edge g977) 23 :=
  ScoreSeed.by_scores ([g977p0, g977p1, g977p3, g977p6] : List (Rule (edge g977))).get 23 9 12 (by decide) middle160

noncomputable def site028388368v14 : LeafCertificates.Entry :=
  ⟨"c16-028388368",PortBatch.entry028388368.tree,14,true,12,LeafCertificates.tail PortBatch.entry028388368.tree 14 true g1202 28 12
    (by exact @PortBatch.case028388368) (by exact @boundg1202) (by decide) {14,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site324186650v14 : LeafCertificates.Entry :=
  ⟨"c16-324186650",PortBatch.entry324186650.tree,14,false,7,LeafCertificates.tail PortBatch.entry324186650.tree 14 false g2547 24 7
    (by exact @PortBatch.case324186650) (by exact @boundg2547) (by decide) {14,13,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
