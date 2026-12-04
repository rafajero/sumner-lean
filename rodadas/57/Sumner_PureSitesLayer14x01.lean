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
import Sumner_PureSitesLayer01x11
import Sumner_PureSitesLayer01x14
import Sumner_PureSitesLayer01x15
import Sumner_PureSitesLayer01x16
import Sumner_PureSitesLayer01x17
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer03x01
import Sumner_PureSitesLayer03x02
import Sumner_PureSitesLayer03x03
import Sumner_PureSitesLayer03x04
import Sumner_PureSitesLayer04x01
import Sumner_PureSitesLayer04x02
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer07x01
import Sumner_PureSitesLayer08x01
import Sumner_PureSitesLayer09x01
import Sumner_PureSitesLayer13x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g410p3 : Rule (edge g410) :=
  labelled_rule g410 g419 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 0 (by exact @boundg419) (by exact @boundg3) (by decide) (by decide)

def g473p3 : Rule (edge g473) :=
  labelled_rule g473 g478 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg478) (by exact @boundg3) (by decide) (by decide)

noncomputable def site028385220v14 : LeafCertificates.Entry :=
  ⟨"c16-028385220",PortBatch.entry028385220.tree,14,true,7,LeafCertificates.tail PortBatch.entry028385220.tree 14 true g498 23 7
    (by exact @PortBatch.case028385220) (by exact @boundg498) (by decide) {14,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g529p3 : Rule (edge g529) :=
  labelled_rule g529 g533 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg533) (by exact @boundg3) (by decide) (by decide)

def g575p3 : Rule (edge g575) :=
  labelled_rule g575 g578 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg578) (by exact @boundg3) (by decide) (by decide)

theorem boundg602 : Universal (edge g602) 18 :=
  ScoreSeed.by_scores ([g602p0, g602p1, g602p3, g602p4] : List (Rule (edge g602))).get 18 8 9 (by decide) middle85

theorem boundg624 : Universal (edge g624) 19 :=
  ScoreSeed.by_scores ([g624p0, g624p1, g624p2, g624p3] : List (Rule (edge g624))).get 19 8 10 (by decide) middle91

theorem boundg629 : Universal (edge g629) 23 :=
  ScoreSeed.by_scores ([g629p2, g629p1, g629p3, g629p6] : List (Rule (edge g629))).get 23 8 12 (by decide) middle92

noncomputable def site028385221v15 : LeafCertificates.Entry :=
  ⟨"c16-028385221",PortBatch.entry028385221.tree,15,false,7,LeafCertificates.tail PortBatch.entry028385221.tree 15 false g661 23 7
    (by exact @PortBatch.case028385221) (by exact @boundg661) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg676 : Universal (edge g676) 23 :=
  ScoreSeed.by_scores ([g676p2, g676p1, g676p11, g676p7] : List (Rule (edge g676))).get 23 8 12 (by decide) (PortOrder.turn_middle (D:=edge g676) (E:=edge g677) (by decide) middle101 (by decide))

noncomputable def site028385228v15 : LeafCertificates.Entry :=
  ⟨"c16-028385228",PortBatch.entry028385228.tree,15,false,7,LeafCertificates.tail PortBatch.entry028385228.tree 15 false g685 23 7
    (by exact @PortBatch.case028385228) (by exact @boundg685) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg713 : Universal (edge g713) 21 :=
  ScoreSeed.by_scores ([g713p0, g713p7, g713p1, g713p2, g713p5] : List (Rule (edge g713))).get 21 8 11 (by decide) (PortOrder.turn_middle (D:=edge g713) (E:=edge g714) (by decide) middle107 (by decide))

def g735p3 : Rule (edge g735) :=
  labelled_rule g735 g739 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 0 (by exact @boundg739) (by exact @boundg3) (by decide) (by decide)

def g735p4 : Rule (edge g735) :=
  labelled_rule g735 g3 g578 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg3) (by exact @boundg578) (by decide) (by decide)

theorem boundg747 : Universal (edge g747) 23 :=
  ScoreSeed.by_scores ([g747p2, g747p1, g747p5, g747p3] : List (Rule (edge g747))).get 23 8 12 (by decide) middle115

def g782p4 : Rule (edge g782) :=
  labelled_rule g782 g3 g786 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg3) (by exact @boundg786) (by decide) (by decide)

def g840p3 : Rule (edge g840) :=
  labelled_rule g840 g3 g844 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg3) (by exact @boundg844) (by decide) (by decide)

theorem boundg871 : Universal (edge g871) 23 :=
  ScoreSeed.by_scores ([g871p9, g871p8, g871p3] : List (Rule (edge g871))).get 23 7 12 (by decide) middle138

theorem boundg921 : Universal (edge g921) 18 :=
  by_window ([g921p0, g921p3] : List (Rule (edge g921))).get 18 0 9 (by decide) (by decide)

theorem boundg934 : Universal (edge g934) 16 :=
  by_window ([g934p0, g934p3] : List (Rule (edge g934))).get 16 0 8 (by decide) (by decide)

theorem boundg946 : Universal (edge g946) 23 :=
  ScoreSeed.by_scores ([g946p9, g946p8, g946p3] : List (Rule (edge g946))).get 23 7 12 (by decide) (PortOrder.turn_middle (D:=edge g946) (E:=edge g947) (by decide) middle153 (by decide))

theorem boundg964 : Universal (edge g964) 24 :=
  ScoreSeed.by_scores ([g964p7, g964p0, g964p3, g964p2] : List (Rule (edge g964))).get 24 8 13 (by decide) (PortOrder.turn_middle (D:=edge g964) (E:=edge g965) (by decide) middle158 (by decide))

theorem boundg984 : Universal (edge g984) 18 :=
  by_window ([g984p0, g984p3] : List (Rule (edge g984))).get 18 0 9 (by decide) (by decide)

def g977p6 : Rule (edge g977) :=
  labelled_rule g977 g1004 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 0 (by exact @boundg1004) (by exact @boundg3) (by decide) (by decide)

theorem boundg1007 : Universal (edge g1007) 24 :=
  ScoreSeed.by_scores ([g1007p8, g1007p9, g1007p3] : List (Rule (edge g1007))).get 24 8 12 (by decide) middle164

def g1018p3 : Rule (edge g1018) :=
  labelled_rule g1018 g3 g1024 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg3) (by exact @boundg1024) (by decide) (by decide)

noncomputable def site028388366v12 : LeafCertificates.Entry :=
  ⟨"c16-028388366",PortBatch.entry028388366.tree,12,false,9,LeafCertificates.tail PortBatch.entry028388366.tree 12 false g1081 25 9
    (by exact @PortBatch.case028388366) (by exact @boundg1081) (by decide) {12,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388366v13 : LeafCertificates.Entry :=
  ⟨"c16-028388366",PortBatch.entry028388366.tree,13,false,9,LeafCertificates.tail PortBatch.entry028388366.tree 13 false g1081 25 9
    (by exact @PortBatch.case028388366) (by exact @boundg1081) (by decide) {13,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1095 : Universal (edge g1095) 25 :=
  ScoreSeed.by_scores ([g1095p2, g1095p8] : List (Rule (edge g1095))).get 25 11 15 (by decide) (PortOrder.turn_middle (D:=edge g1095) (E:=edge g1096) (by decide) middle178 (by decide))

noncomputable def site028388367v3 : LeafCertificates.Entry :=
  ⟨"c16-028388367",PortBatch.entry028388367.tree,3,false,9,LeafCertificates.tail PortBatch.entry028388367.tree 3 false g1113 25 9
    (by exact @PortBatch.case028388367) (by exact @boundg1113) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388367v4 : LeafCertificates.Entry :=
  ⟨"c16-028388367",PortBatch.entry028388367.tree,4,false,9,LeafCertificates.tail PortBatch.entry028388367.tree 4 false g1113 25 9
    (by exact @PortBatch.case028388367) (by exact @boundg1113) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388367v5 : LeafCertificates.Entry :=
  ⟨"c16-028388367",PortBatch.entry028388367.tree,5,false,9,LeafCertificates.tail PortBatch.entry028388367.tree 5 false g1113 25 9
    (by exact @PortBatch.case028388367) (by exact @boundg1113) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388367v6 : LeafCertificates.Entry :=
  ⟨"c16-028388367",PortBatch.entry028388367.tree,6,false,9,LeafCertificates.tail PortBatch.entry028388367.tree 6 false g1113 25 9
    (by exact @PortBatch.case028388367) (by exact @boundg1113) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388367v7 : LeafCertificates.Entry :=
  ⟨"c16-028388367",PortBatch.entry028388367.tree,7,false,9,LeafCertificates.tail PortBatch.entry028388367.tree 7 false g1137 25 9
    (by exact @PortBatch.case028388367) (by exact @boundg1137) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1156 : Universal (edge g1156) 26 :=
  ScoreSeed.by_scores ([g1156p0, g1156p8] : List (Rule (edge g1156))).get 26 10 15 (by decide) (PortOrder.turn_middle (D:=edge g1156) (E:=edge g1157) (by decide) middle188 (by decide))

def g1165p8 : Rule (edge g1165) :=
  labelled_rule g1165 g1167 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg1167) (by exact @boundg3) (by decide) (by decide)

def g1165p3 : Rule (edge g1165) :=
  labelled_rule g1165 g3 g1179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 24 (by exact @boundg3) (by exact @boundg1179) (by decide) (by decide)

theorem boundg1198 : Universal (edge g1198) 17 :=
  ScoreSeed.by_scores ([g1198p2, g1198p1, g1198p3] : List (Rule (edge g1198))).get 17 7 9 (by decide) (PortOrder.turn_middle (D:=edge g1198) (E:=edge g1199) (by decide) middle196 (by decide))

theorem boundg1205 : Universal (edge g1205) 16 :=
  ScoreSeed.by_scores ([g1205p2, g1205p1, g1205p3] : List (Rule (edge g1205))).get 16 7 8 (by decide) (PortOrder.turn_middle (D:=edge g1205) (E:=edge g1206) (by decide) middle198 (by decide))

def g1221p8 : Rule (edge g1221) :=
  labelled_rule g1221 g1223 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg1223) (by exact @boundg3) (by decide) (by decide)

def g1221p3 : Rule (edge g1221) :=
  labelled_rule g1221 g3 g1225 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 24 (by exact @boundg3) (by exact @boundg1225) (by decide) (by decide)

theorem boundg1227 : Universal (edge g1227) 27 :=
  ScoreSeed.by_scores ([g1227p9, g1227p1, g1227p3] : List (Rule (edge g1227))).get 27 12 15 (by decide) (PortOrder.turn_middle (D:=edge g1227) (E:=edge g1228) (by decide) middle202 (by decide))

noncomputable def site125393888v8 : LeafCertificates.Entry :=
  ⟨"c16-125393888",PortBatch.entry125393888.tree,8,false,9,LeafCertificates.tail PortBatch.entry125393888.tree 8 false g1452 26 9
    (by exact @PortBatch.case125393888) (by exact @boundg1452) (by decide) {8,7,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1464 : Universal (edge g1464) 26 :=
  LeafCertificates.relabel g1464 g1452 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1452) (by decide)

noncomputable def site125393889v8 : LeafCertificates.Entry :=
  ⟨"c16-125393889",PortBatch.entry125393889.tree,8,false,8,LeafCertificates.tail PortBatch.entry125393889.tree 8 false g1496 25 8
    (by exact @PortBatch.case125393889) (by exact @boundg1496) (by decide) {8,7,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125393889v15 : LeafCertificates.Entry :=
  ⟨"c16-125393889",PortBatch.entry125393889.tree,15,false,11,LeafCertificates.tail PortBatch.entry125393889.tree 15 false g1507 27 11
    (by exact @PortBatch.case125393889) (by exact @boundg1507) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125393898v10 : LeafCertificates.Entry :=
  ⟨"c16-125393898",PortBatch.entry125393898.tree,10,false,10,LeafCertificates.tail PortBatch.entry125393898.tree 10 false g1532 26 10
    (by exact @PortBatch.case125393898) (by exact @boundg1532) (by decide) {10,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1540 : Universal (edge g1540) 26 :=
  LeafCertificates.relabel g1540 g1532 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1532) (by decide)

noncomputable def site125394034v15 : LeafCertificates.Entry :=
  ⟨"c16-125394034",PortBatch.entry125394034.tree,15,false,10,LeafCertificates.tail PortBatch.entry125394034.tree 15 false g1613 26 10
    (by exact @PortBatch.case125394034) (by exact @boundg1613) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394296v10 : LeafCertificates.Entry :=
  ⟨"c16-125394296",PortBatch.entry125394296.tree,10,false,10,LeafCertificates.tail PortBatch.entry125394296.tree 10 false g1642 26 10
    (by exact @PortBatch.case125394296) (by exact @boundg1642) (by decide) {10,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394296v11 : LeafCertificates.Entry :=
  ⟨"c16-125394296",PortBatch.entry125394296.tree,11,false,1,LeafCertificates.tail PortBatch.entry125394296.tree 11 false g1647 18 1
    (by exact @PortBatch.case125394296) (by exact @boundg1647) (by decide) {11,0,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394296v12 : LeafCertificates.Entry :=
  ⟨"c16-125394296",PortBatch.entry125394296.tree,12,true,2,LeafCertificates.tail PortBatch.entry125394296.tree 12 true g1648 20 2
    (by exact @PortBatch.case125394296) (by exact @boundg1648) (by decide) {12,11,13,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1651 : Universal (edge g1651) 26 :=
  LeafCertificates.relabel g1651 g1642 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1642) (by decide)

theorem boundg1679 : Universal (edge g1679) 20 :=
  LeafCertificates.relabel g1679 g1648 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14]).get false (by decide) (by decide) (by exact @boundg1648) (by decide)

noncomputable def site125394306v7 : LeafCertificates.Entry :=
  ⟨"c16-125394306",PortBatch.entry125394306.tree,7,true,2,LeafCertificates.tail PortBatch.entry125394306.tree 7 true g1691 20 2
    (by exact @PortBatch.case125394306) (by exact @boundg1691) (by decide) {7,6,8,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1697 : Universal (edge g1697) 20 :=
  LeafCertificates.relabel g1697 g1691 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1691) (by decide)

noncomputable def site125394306v15 : LeafCertificates.Entry :=
  ⟨"c16-125394306",PortBatch.entry125394306.tree,15,false,10,LeafCertificates.tail PortBatch.entry125394306.tree 15 false g1699 26 10
    (by exact @PortBatch.case125394306) (by exact @boundg1699) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site206683162v13 : LeafCertificates.Entry :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,13,true,7,LeafCertificates.tail PortBatch.entry206683162.tree 13 true g1830 24 7
    (by exact @PortBatch.case206683162) (by exact @boundg1830) (by decide) {13,12,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site214468140v4 : LeafCertificates.Entry :=
  ⟨"c16-214468140",PortBatch.entry214468140.tree,4,true,11,LeafCertificates.tail PortBatch.entry214468140.tree 4 true g1846 27 11
    (by exact @PortBatch.case214468140) (by exact @boundg1846) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site214468140v5 : LeafCertificates.Entry :=
  ⟨"c16-214468140",PortBatch.entry214468140.tree,5,true,11,LeafCertificates.tail PortBatch.entry214468140.tree 5 true g1846 27 11
    (by exact @PortBatch.case214468140) (by exact @boundg1846) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site214468140v6 : LeafCertificates.Entry :=
  ⟨"c16-214468140",PortBatch.entry214468140.tree,6,true,11,LeafCertificates.tail PortBatch.entry214468140.tree 6 true g1846 27 11
    (by exact @PortBatch.case214468140) (by exact @boundg1846) (by decide) {6,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site214468140v7 : LeafCertificates.Entry :=
  ⟨"c16-214468140",PortBatch.entry214468140.tree,7,true,0,LeafCertificates.tail PortBatch.entry214468140.tree 7 true g1857 18 0
    (by exact @PortBatch.case214468140) (by exact @boundg1857) (by decide) {7,1,8,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site214468140v13 : LeafCertificates.Entry :=
  ⟨"c16-214468140",PortBatch.entry214468140.tree,13,true,4,LeafCertificates.tail PortBatch.entry214468140.tree 13 true g1883 22 4
    (by exact @PortBatch.case214468140) (by exact @boundg1883) (by decide) {13,12,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314065084v4 : LeafCertificates.Entry :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,4,true,12,LeafCertificates.tail PortBatch.entry314065084.tree 4 true g2247 28 12
    (by exact @PortBatch.case314065084) (by exact @boundg2247) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314065084v5 : LeafCertificates.Entry :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,5,true,12,LeafCertificates.tail PortBatch.entry314065084.tree 5 true g2247 28 12
    (by exact @PortBatch.case314065084) (by exact @boundg2247) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314065084v6 : LeafCertificates.Entry :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,6,true,12,LeafCertificates.tail PortBatch.entry314065084.tree 6 true g2247 28 12
    (by exact @PortBatch.case314065084) (by exact @boundg2247) (by decide) {6,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2275 : Universal (edge g2275) 28 :=
  ScoreSeed.by_scores ([g2275p2, g2275p9] : List (Rule (edge g2275))).get 28 12 14 (by decide) middle285

theorem boundg2368 : Universal (edge g2368) 24 :=
  combine_pieces g2368 g2369 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2369) (by exact @boundg24) (by decide) (by decide)

theorem boundg2379 : Universal (edge g2379) 24 :=
  combine_pieces g2379 g2380 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    24 2 (by exact @boundg2380) (by exact @boundg24) (by decide) (by decide)

def g2525p6 : Rule (edge g2525) :=
  labelled_rule g2525 g2522 g2528 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 12 (by exact @boundg2522) (by exact @boundg2528) (by decide) (by decide)

theorem boundg2550 : Universal (edge g2550) 20 :=
  by_window ([g2550p6, g2550p3] : List (Rule (edge g2550))).get 20 0 10 (by decide) (by decide)

noncomputable def site326495956v12 : LeafCertificates.Entry :=
  ⟨"c16-326495956",PortBatch.entry326495956.tree,12,true,2,LeafCertificates.tail PortBatch.entry326495956.tree 12 true g2600 21 2
    (by exact @PortBatch.case326495956) (by exact @boundg2600) (by decide) {12,0,13,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site326495956v13 : LeafCertificates.Entry :=
  ⟨"c16-326495956",PortBatch.entry326495956.tree,13,false,12,LeafCertificates.tail PortBatch.entry326495956.tree 13 false g2601 28 12
    (by exact @PortBatch.case326495956) (by exact @boundg2601) (by decide) {13,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site326495956v14 : LeafCertificates.Entry :=
  ⟨"c16-326495956",PortBatch.entry326495956.tree,14,false,12,LeafCertificates.tail PortBatch.entry326495956.tree 14 false g2601 28 12
    (by exact @PortBatch.case326495956) (by exact @boundg2601) (by decide) {14,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site326495956v15 : LeafCertificates.Entry :=
  ⟨"c16-326495956",PortBatch.entry326495956.tree,15,false,12,LeafCertificates.tail PortBatch.entry326495956.tree 15 false g2601 28 12
    (by exact @PortBatch.case326495956) (by exact @boundg2601) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2695p2 : Rule (edge g2695) :=
  labelled_rule g2695 g2699 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg2699) (by exact @boundg3) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
