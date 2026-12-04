import Sumner_LeafCertificates
import Sumner_PureSites01
import Sumner_PureSitesLayer01x01
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x03
import Sumner_PureSitesLayer01x04
import Sumner_PureSitesLayer01x05
import Sumner_PureSitesLayer01x06
import Sumner_PureSitesLayer01x07
import Sumner_PureSitesLayer01x08
import Sumner_PureSitesLayer01x09
import Sumner_PureSitesLayer01x10
import Sumner_PureSitesLayer01x14
import Sumner_PureSitesLayer01x15
import Sumner_PureSitesLayer01x16
import Sumner_PureSitesLayer01x17
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer02x05
import Sumner_PureSitesLayer03x01
import Sumner_PureSitesLayer03x02
import Sumner_PureSitesLayer03x05
import Sumner_PureSitesLayer04x01
import Sumner_PureSitesLayer04x02
import Sumner_PureSitesLayer04x04
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer06x01
import Sumner_PureSitesLayer06x03
import Sumner_PureSitesLayer07x01
import Sumner_PureSitesLayer12x01
import Sumner_PureSitesLayer14x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg410 : Universal (edge g410) 25 :=
  ScoreSeed.by_scores ([g410p2, g410p1, g410p3] : List (Rule (edge g410))).get 25 10 13 (by decide) middle47

theorem boundg473 : Universal (edge g473) 20 :=
  ScoreSeed.by_scores ([g473p0, g473p1, g473p3, g473p4] : List (Rule (edge g473))).get 20 9 10 (by decide) middle59

theorem boundg529 : Universal (edge g529) 23 :=
  ScoreSeed.by_scores ([g529p2, g529p1, g529p0, g529p3] : List (Rule (edge g529))).get 23 8 12 (by decide) middle69

theorem boundg575 : Universal (edge g575) 23 :=
  ScoreSeed.by_scores ([g575p1, g575p0, g575p3, g575p5] : List (Rule (edge g575))).get 23 10 13 (by decide) middle79

def g597p3 : Rule (edge g597) :=
  labelled_rule g597 g602 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg602) (by exact @boundg3) (by decide) (by decide)

def g597p5 : Rule (edge g597) :=
  labelled_rule g597 g3 g624 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 19 (by exact @boundg3) (by exact @boundg624) (by decide) (by decide)

noncomputable def site028385221v14 : LeafCertificates.Entry :=
  ⟨"c16-028385221",PortBatch.entry028385221.tree,14,true,7,LeafCertificates.tail PortBatch.entry028385221.tree 14 true g629 23 7
    (by exact @PortBatch.case028385221) (by exact @boundg629) (by decide) {14,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385228v7 : LeafCertificates.Entry :=
  ⟨"c16-028385228",PortBatch.entry028385228.tree,7,true,7,LeafCertificates.tail PortBatch.entry028385228.tree 7 true g676 23 7
    (by exact @PortBatch.case028385228) (by exact @boundg676) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg684 : Universal (edge g684) 23 :=
  LeafCertificates.relabel g684 g676 ([0, 7, 8, 9, 10, 11, 12, 13, 1, 2, 3, 4, 5, 6, 14]).get false (by decide) (by decide) (by exact @boundg676) (by decide)

def g710p10 : Rule (edge g710) :=
  labelled_rule g710 g3 g713 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg3) (by exact @boundg713) (by decide) (by decide)

theorem boundg735 : Universal (edge g735) 22 :=
  ScoreSeed.by_scores ([g735p0, g735p1, g735p3, g735p4] : List (Rule (edge g735))).get 22 9 12 (by decide) (PortOrder.turn_middle (D:=edge g735) (E:=edge g736) (by decide) middle112 (by decide))

noncomputable def site028385229v14 : LeafCertificates.Entry :=
  ⟨"c16-028385229",PortBatch.entry028385229.tree,14,true,7,LeafCertificates.tail PortBatch.entry028385229.tree 14 true g747 23 7
    (by exact @PortBatch.case028385229) (by exact @boundg747) (by decide) {14,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg782 : Universal (edge g782) 24 :=
  ScoreSeed.by_scores ([g782p0, g782p1, g782p2, g782p4, g782p7] : List (Rule (edge g782))).get 24 9 12 (by decide) middle121

theorem boundg840 : Universal (edge g840) 22 :=
  ScoreSeed.by_scores ([g840p7, g840p0, g840p3] : List (Rule (edge g840))).get 22 8 12 (by decide) middle130

noncomputable def site028387620v14 : LeafCertificates.Entry :=
  ⟨"c16-028387620",PortBatch.entry028387620.tree,14,false,7,LeafCertificates.tail PortBatch.entry028387620.tree 14 false g871 23 7
    (by exact @PortBatch.case028387620) (by exact @boundg871) (by decide) {14,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387620v15 : LeafCertificates.Entry :=
  ⟨"c16-028387620",PortBatch.entry028387620.tree,15,false,7,LeafCertificates.tail PortBatch.entry028387620.tree 15 false g871 23 7
    (by exact @PortBatch.case028387620) (by exact @boundg871) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g917p3 : Rule (edge g917) :=
  labelled_rule g917 g3 g921 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg3) (by exact @boundg921) (by decide) (by decide)

def g932p3 : Rule (edge g932) :=
  labelled_rule g932 g3 g934 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg3) (by exact @boundg934) (by decide) (by decide)

noncomputable def site028387621v14 : LeafCertificates.Entry :=
  ⟨"c16-028387621",PortBatch.entry028387621.tree,14,false,7,LeafCertificates.tail PortBatch.entry028387621.tree 14 false g946 23 7
    (by exact @PortBatch.case028387621) (by exact @boundg946) (by decide) {14,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387621v15 : LeafCertificates.Entry :=
  ⟨"c16-028387621",PortBatch.entry028387621.tree,15,false,7,LeafCertificates.tail PortBatch.entry028387621.tree 15 false g946 23 7
    (by exact @PortBatch.case028387621) (by exact @boundg946) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387622v7 : LeafCertificates.Entry :=
  ⟨"c16-028387622",PortBatch.entry028387622.tree,7,true,8,LeafCertificates.tail PortBatch.entry028387622.tree 7 true g964 24 8
    (by exact @PortBatch.case028387622) (by exact @boundg964) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g981p3 : Rule (edge g981) :=
  labelled_rule g981 g3 g984 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg3) (by exact @boundg984) (by decide) (by decide)

noncomputable def site028387622v14 : LeafCertificates.Entry :=
  ⟨"c16-028387622",PortBatch.entry028387622.tree,14,false,8,LeafCertificates.tail PortBatch.entry028387622.tree 14 false g1007 24 8
    (by exact @PortBatch.case028387622) (by exact @boundg1007) (by decide) {14,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387622v15 : LeafCertificates.Entry :=
  ⟨"c16-028387622",PortBatch.entry028387622.tree,15,false,8,LeafCertificates.tail PortBatch.entry028387622.tree 15 false g1007 24 8
    (by exact @PortBatch.case028387622) (by exact @boundg1007) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1018 : Universal (edge g1018) 24 :=
  ScoreSeed.by_scores ([g1018p2, g1018p1, g1018p3] : List (Rule (edge g1018))).get 24 9 14 (by decide) (PortOrder.turn_middle (D:=edge g1018) (E:=edge g1019) (by decide) middle167 (by decide))

noncomputable def site028388366v14 : LeafCertificates.Entry :=
  ⟨"c16-028388366",PortBatch.entry028388366.tree,14,true,9,LeafCertificates.tail PortBatch.entry028388366.tree 14 true g1095 25 9
    (by exact @PortBatch.case028388366) (by exact @boundg1095) (by decide) {14,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388367v14 : LeafCertificates.Entry :=
  ⟨"c16-028388367",PortBatch.entry028388367.tree,14,true,10,LeafCertificates.tail PortBatch.entry028388367.tree 14 true g1156 26 10
    (by exact @PortBatch.case028388367) (by exact @boundg1156) (by decide) {14,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1165 : Universal (edge g1165) 26 :=
  ScoreSeed.by_scores ([g1165p8, g1165p1, g1165p3] : List (Rule (edge g1165))).get 26 11 14 (by decide) (PortOrder.turn_middle (D:=edge g1165) (E:=edge g1166) (by decide) middle190 (by decide))

theorem boundg1197 : Universal (edge g1197) 17 :=
  combine_pieces g1197 g1198 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inl 9, .inl 10]).get
    17 4 (by exact @boundg1198) (by exact @boundg6) (by decide) (by decide)

theorem boundg1204 : Universal (edge g1204) 16 :=
  combine_pieces g1204 g1205 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inl 9]).get
    16 4 (by exact @boundg1205) (by exact @boundg6) (by decide) (by decide)

theorem boundg1221 : Universal (edge g1221) 25 :=
  ScoreSeed.by_scores ([g1221p8, g1221p1, g1221p3] : List (Rule (edge g1221))).get 25 11 13 (by decide) (PortOrder.turn_middle (D:=edge g1221) (E:=edge g1222) (by decide) middle201 (by decide))

noncomputable def site028388368v15 : LeafCertificates.Entry :=
  ⟨"c16-028388368",PortBatch.entry028388368.tree,15,false,11,LeafCertificates.tail PortBatch.entry028388368.tree 15 false g1227 27 11
    (by exact @PortBatch.case028388368) (by exact @boundg1227) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125393888v13 : LeafCertificates.Entry :=
  ⟨"c16-125393888",PortBatch.entry125393888.tree,13,false,9,LeafCertificates.tail PortBatch.entry125393888.tree 13 false g1464 26 9
    (by exact @PortBatch.case125393888) (by exact @boundg1464) (by decide) {13,12,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125393898v15 : LeafCertificates.Entry :=
  ⟨"c16-125393898",PortBatch.entry125393898.tree,15,false,10,LeafCertificates.tail PortBatch.entry125393898.tree 15 false g1540 26 10
    (by exact @PortBatch.case125393898) (by exact @boundg1540) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394296v15 : LeafCertificates.Entry :=
  ⟨"c16-125394296",PortBatch.entry125394296.tree,15,false,10,LeafCertificates.tail PortBatch.entry125394296.tree 15 false g1651 26 10
    (by exact @PortBatch.case125394296) (by exact @boundg1651) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394297v12 : LeafCertificates.Entry :=
  ⟨"c16-125394297",PortBatch.entry125394297.tree,12,true,2,LeafCertificates.tail PortBatch.entry125394297.tree 12 true g1679 20 2
    (by exact @PortBatch.case125394297) (by exact @boundg1679) (by decide) {12,11,13,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394306v12 : LeafCertificates.Entry :=
  ⟨"c16-125394306",PortBatch.entry125394306.tree,12,true,2,LeafCertificates.tail PortBatch.entry125394306.tree 12 true g1697 20 2
    (by exact @PortBatch.case125394306) (by exact @boundg1697) (by decide) {12,11,13,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314128340v4 : LeafCertificates.Entry :=
  ⟨"c16-314128340",PortBatch.entry314128340.tree,4,false,12,LeafCertificates.tail PortBatch.entry314128340.tree 4 false g2275 28 12
    (by exact @PortBatch.case314128340) (by exact @boundg2275) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314128340v5 : LeafCertificates.Entry :=
  ⟨"c16-314128340",PortBatch.entry314128340.tree,5,false,12,LeafCertificates.tail PortBatch.entry314128340.tree 5 false g2275 28 12
    (by exact @PortBatch.case314128340) (by exact @boundg2275) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314128340v6 : LeafCertificates.Entry :=
  ⟨"c16-314128340",PortBatch.entry314128340.tree,6,false,12,LeafCertificates.tail PortBatch.entry314128340.tree 6 false g2275 28 12
    (by exact @PortBatch.case314128340) (by exact @boundg2275) (by decide) {6,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site318015378v3 : LeafCertificates.Entry :=
  ⟨"c16-318015378",PortBatch.entry318015378.tree,3,false,6,LeafCertificates.tail PortBatch.entry318015378.tree 3 false g2368 24 6
    (by exact @PortBatch.case318015378) (by exact @boundg2368) (by decide) {3,2,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2374 : Universal (edge g2374) 24 :=
  LeafCertificates.relabel g2374 g2368 ([0, 1, 6, 7, 8, 9, 10, 2, 3, 4, 5, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg2368) (by decide)

noncomputable def site318015378v13 : LeafCertificates.Entry :=
  ⟨"c16-318015378",PortBatch.entry318015378.tree,13,true,6,LeafCertificates.tail PortBatch.entry318015378.tree 13 true g2379 24 6
    (by exact @PortBatch.case318015378) (by exact @boundg2379) (by decide) {13,12,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2525 : Universal (edge g2525) 24 :=
  by_window ([g2525p11, g2525p6] : List (Rule (edge g2525))).get 24 0 12 (by decide) (by decide)

def g2548p4 : Rule (edge g2548) :=
  labelled_rule g2548 g3 g2550 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg3) (by exact @boundg2550) (by decide) (by decide)

theorem boundg2695 : Universal (edge g2695) 26 :=
  ScoreSeed.by_scores ([g2695p0, g2695p1, g2695p2] : List (Rule (edge g2695))).get 26 11 15 (by decide) middle309

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
