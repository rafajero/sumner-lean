import Sumner_LeafCertificates
import Sumner_PureSites03
import Sumner_PureSitesLayer01x03
import Sumner_PureSitesLayer01x06
import Sumner_PureSitesLayer01x07
import Sumner_PureSitesLayer01x08
import Sumner_PureSitesLayer01x09
import Sumner_PureSitesLayer01x10
import Sumner_PureSitesLayer01x11
import Sumner_PureSitesLayer01x12
import Sumner_PureSitesLayer01x13
import Sumner_PureSitesLayer01x14
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer03x03
import Sumner_PureSitesLayer03x04
import Sumner_PureSitesLayer04x01
import Sumner_PureSitesLayer04x02
import Sumner_PureSitesLayer04x03

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg1472 : Universal (edge g1472) 11 :=
  PortOrder.by_crossing ([g1472p2] : List (Rule (edge g1472))).get ([a26] : List (PortOrder.Rule (edge g1472))).get 11 5 (by decide) (by decide) (by decide)

theorem boundg1474 : Universal (edge g1474) 12 :=
  combine_pieces g1474 g2 g1475 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 7 (by exact @boundg2) (by exact @boundg1475) (by decide) (by decide)

def g1477p0 : Rule (edge g1477) :=
  labelled_rule g1477 g1479 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg1479) (by exact @boundg3) (by decide) (by decide)

def g1481p3 : Rule (edge g1481) :=
  labelled_rule g1481 g3 g1484 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg1484) (by decide) (by decide)

theorem boundg1501 : Universal (edge g1501) 7 :=
  LeafCertificates.relabel g1501 g1346 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @boundg1346) (by decide)

theorem boundg1502 : Universal (edge g1502) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1502))).get ([a27] : List (PortOrder.Rule (edge g1502))).get 28 14 (by decide) (by decide) (by decide)

def g1512p1 : Rule (edge g1512) :=
  labelled_rule g1512 g101 g1514 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 5 (by exact @boundg101) (by exact @boundg1514) (by decide) (by decide)

noncomputable def site125393898v0 : LeafCertificates.Entry :=
  ⟨"c16-125393898",PortBatch.entry125393898.tree,0,true,0,LeafCertificates.tail PortBatch.entry125393898.tree 0 true g1515 17 0
    (by exact @PortBatch.case125393898) (by exact @boundg1515) (by decide) {0,1,6,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394024v0 : LeafCertificates.Entry :=
  ⟨"c16-125394024",PortBatch.entry125394024.tree,0,true,0,LeafCertificates.tail PortBatch.entry125394024.tree 0 true g1541 17 0
    (by exact @PortBatch.case125394024) (by exact @boundg1541) (by decide) {0,1,6,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1548 : Universal (edge g1548) 10 :=
  combine_pieces g1548 g1332 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @boundg1332) (by exact @boundg14) (by decide) (by decide)

theorem boundg1557 : Universal (edge g1557) 9 :=
  combine_pieces g1557 g1346 g78 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    7 4 (by exact @boundg1346) (by exact @boundg78) (by decide) (by decide)

def g1573p5 : Rule (edge g1573) :=
  labelled_rule g1573 g3 g1574 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg1574) (by decide) (by decide)

theorem boundg1577 : Universal (edge g1577) 10 :=
  combine_pieces g1577 g1332 g1103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @boundg1332) (by exact @boundg1103) (by decide) (by decide)

theorem boundg1581 : Universal (edge g1581) 12 :=
  combine_pieces g1581 g1346 g1475 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    7 7 (by exact @boundg1346) (by exact @boundg1475) (by decide) (by decide)

def g1598p1 : Rule (edge g1598) :=
  labelled_rule g1598 g11 g1514 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 5 (by exact @boundg11) (by exact @boundg1514) (by decide) (by decide)

theorem boundg1599 : Universal (edge g1599) 17 :=
  combine_pieces g1599 g1346 g1516 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    7 12 (by exact @boundg1346) (by exact @boundg1516) (by decide) (by decide)

noncomputable def site125394296v0 : LeafCertificates.Entry :=
  ⟨"c16-125394296",PortBatch.entry125394296.tree,0,true,0,LeafCertificates.tail PortBatch.entry125394296.tree 0 true g1614 16 0
    (by exact @PortBatch.case125394296) (by exact @boundg1614) (by decide) {0,1,6,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1634 : Universal (edge g1634) 13 :=
  by_window ([g1634p6, g1634p1] : List (Rule (edge g1634))).get 13 0 4 (by decide) (by decide)

theorem boundg1637 : Universal (edge g1637) 9 :=
  combine_pieces g1637 g1398 g78 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    6 4 (by exact @boundg1398) (by exact @boundg78) (by decide) (by decide)

theorem boundg1667 : Universal (edge g1667) 27 :=
  ScoreSeed.by_scores ([g1667p0, g1667p6] : List (Rule (edge g1667))).get 27 12 15 (by decide) (PortOrder.turn_middle (D:=edge g1667) (E:=edge g1668) (by decide) middle246 (by decide))

def g1685p6 : Rule (edge g1685) :=
  labelled_rule g1685 g3 g1686 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg1686) (by decide) (by decide)

def g1685p1 : Rule (edge g1685) :=
  labelled_rule g1685 g708 g1514 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 5 (by exact @boundg708) (by exact @boundg1514) (by decide) (by decide)

noncomputable def site125432633v0 : LeafCertificates.Entry :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,0,true,0,LeafCertificates.tail PortBatch.entry125432633.tree 0 true g1700 18 0
    (by exact @PortBatch.case125432633) (by exact @boundg1700) (by decide) {0,1,6,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1702 : Universal (edge g1702) 20 :=
  by_window ([g1702p1] : List (Rule (edge g1702))).get 20 0 10 (by decide) (by decide)

theorem boundg1706 : Universal (edge g1706) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1706))).get ([a34] : List (PortOrder.Rule (edge g1706))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg1710 : Universal (edge g1710) 8 :=
  LeafCertificates.relabel g1710 g1442 ([1, 0, 4, 3, 2, 6, 5]).get false (by decide) (by decide) (by exact @boundg1442) (by decide)

theorem boundg1712 : Universal (edge g1712) 14 :=
  LeafCertificates.relabel g1712 g1461 ([5, 6, 7, 8, 3, 2, 1, 0, 4, 11, 10, 9, 13, 12]).get false (by decide) (by decide) (by exact @boundg1461) (by decide)

theorem boundg1717 : Universal (edge g1717) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1717))).get ([a36] : List (PortOrder.Rule (edge g1717))).get 26 13 (by decide) (by decide) (by decide)

theorem boundg1719 : Universal (edge g1719) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1719))).get ([a37] : List (PortOrder.Rule (edge g1719))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg1722 : Universal (edge g1722) 14 :=
  LeafCertificates.relabel g1722 g1320 ([0, 1, 2, 3, 4, 12, 11, 10, 13, 6, 7, 8, 9, 5]).get false (by decide) (by decide) (by exact @boundg1320) (by decide)

noncomputable def site125432633v11 : LeafCertificates.Entry :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,11,false,2,LeafCertificates.tail PortBatch.entry125432633.tree 11 false g1723 20 2
    (by exact @PortBatch.case125432633) (by exact @boundg1723) (by decide) {11,0,12,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125432633v15 : LeafCertificates.Entry :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,15,true,12,LeafCertificates.tail PortBatch.entry125432633.tree 15 true g1729 28 12
    (by exact @PortBatch.case125432633) (by exact @boundg1729) (by decide) {15,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1730 : Universal (edge g1730) 18 :=
  LeafCertificates.relabel g1730 g1700 ([8, 7, 6, 5, 9, 12, 11, 10, 14, 13, 1, 2, 3, 4, 0]).get true (by decide) (by decide) (by exact @boundg1700) (by decide)

def g1732p6 : Rule (edge g1732) :=
  labelled_rule g1732 g3 g1733 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg1733) (by decide) (by decide)

noncomputable def a40 : PortOrder.Rule (edge g1732) :=
  PortOrder.labelled g1732 (PortOrder.four 4 0 5 0) (PortOrder.four 4 0 8 0) (PortOrder.four 9 0 8 0)
    (PortOrder.forests g1735 g3 g1344 g3) (PortOrder.four_bounds g1735 g3 g1344 g3 (by exact @boundg1735) (by exact @boundg3) (by exact @boundg1344) (by exact @boundg3))
    a40roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1732.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1735 g3 g1344 g3) p)) (a40roles e.1) (a40roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1739 : Universal (edge g1739) 8 :=
  by_window ([g1739p2, g1739p4] : List (Rule (edge g1739))).get 8 4 0 (by decide) (by decide)

theorem boundg1745 : Universal (edge g1745) 11 :=
  by_window ([g1745p4, g1745p3] : List (Rule (edge g1745))).get 11 0 4 (by decide) (by decide)

noncomputable def a44 : PortOrder.Rule (edge g1747) :=
  PortOrder.labelled g1747 (PortOrder.four 4 0 9 0) (PortOrder.four 4 0 9 0) (PortOrder.four 13 0 9 0)
    (PortOrder.forests g1735 g3 g1749 g3) (PortOrder.four_bounds g1735 g3 g1749 g3 (by exact @boundg1735) (by exact @boundg3) (by exact @boundg1749) (by exact @boundg3))
    a44roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1747.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1735 g3 g1749 g3) p)) (a44roles e.1) (a44roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1752 : Universal (edge g1752) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1752))).get ([a45] : List (PortOrder.Rule (edge g1752))).get 26 13 (by decide) (by decide) (by decide)

theorem boundg1754 : Universal (edge g1754) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1754))).get ([a46] : List (PortOrder.Rule (edge g1754))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg1767 : Universal (edge g1767) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1767))).get ([a48, a49] : List (PortOrder.Rule (edge g1767))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def a50 : PortOrder.Rule (edge g1772) :=
  PortOrder.labelled g1772 (PortOrder.four 4 0 5 0) (PortOrder.four 4 0 8 0) (PortOrder.four 9 0 8 0)
    (PortOrder.forests g193 g3 g1344 g3) (PortOrder.four_bounds g193 g3 g1344 g3 (by exact @boundg193) (by exact @boundg3) (by exact @boundg1344) (by exact @boundg3))
    a50roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1772.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g193 g3 g1344 g3) p)) (a50roles e.1) (a50roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1778 : Universal (edge g1778) 8 :=
  by_window ([g1778p0, g1778p4] : List (Rule (edge g1778))).get 8 4 0 (by decide) (by decide)

theorem boundg1782 : Universal (edge g1782) 12 :=
  combine_pieces g1782 g1783 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg1783) (by exact @boundg1288) (by decide) (by decide)

noncomputable def a54 : PortOrder.Rule (edge g1785) :=
  PortOrder.labelled g1785 (PortOrder.four 4 0 9 0) (PortOrder.four 4 0 9 0) (PortOrder.four 13 0 9 0)
    (PortOrder.forests g193 g3 g1749 g3) (PortOrder.four_bounds g193 g3 g1749 g3 (by exact @boundg193) (by exact @boundg3) (by exact @boundg1749) (by exact @boundg3))
    a54roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1785.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g193 g3 g1749 g3) p)) (a54roles e.1) (a54roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1789 : Universal (edge g1789) 11 :=
  combine_pieces g1789 g1783 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg1783) (by exact @boundg24) (by decide) (by decide)

theorem boundg1793 : Universal (edge g1793) 14 :=
  combine_pieces g1793 g1783 g11 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg1783) (by exact @boundg11) (by decide) (by decide)

theorem boundg1796 : Universal (edge g1796) 9 :=
  LeafCertificates.relabel g1796 g1749 ([8, 4, 5, 6, 7, 1, 2, 3, 0]).get true (by decide) (by decide) (by exact @boundg1749) (by decide)

noncomputable def site206679362v11 : LeafCertificates.Entry :=
  ⟨"c16-206679362",PortBatch.entry206679362.tree,11,true,12,LeafCertificates.tail PortBatch.entry206679362.tree 11 true g1797 28 12
    (by exact @PortBatch.case206679362) (by exact @boundg1797) (by decide) {11,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site206683162v0 : LeafCertificates.Entry :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,0,true,3,LeafCertificates.tail PortBatch.entry206683162.tree 0 true g1805 20 3
    (by exact @PortBatch.case206683162) (by exact @boundg1805) (by decide) {0,1,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site206683162v1 : LeafCertificates.Entry :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,1,false,0,LeafCertificates.tail PortBatch.entry206683162.tree 1 false g1806 18 0
    (by exact @PortBatch.case206683162) (by exact @boundg1806) (by decide) {1,0,2,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1808p0 : Rule (edge g1808) :=
  labelled_rule g1808 g1809 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg1809) (by exact @boundg3) (by decide) (by decide)

noncomputable def a58 : PortOrder.Rule (edge g1811) :=
  PortOrder.labelled g1811 (PortOrder.four 0 6 4 0) (PortOrder.four 0 8 4 0) (PortOrder.four 0 8 10 0)
    (PortOrder.forests g3 g1812 g193 g3) (PortOrder.four_bounds g3 g1812 g193 g3 (by exact @boundg3) (by exact @boundg1812) (by exact @boundg193) (by exact @boundg3))
    a58roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1811.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1812 g193 g3) p)) (a58roles e.1) (a58roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1818 : Universal (edge g1818) 20 :=
  combine_pieces g1818 g1819 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 4 (by exact @boundg1819) (by exact @boundg69) (by decide) (by decide)

theorem boundg1827 : Universal (edge g1827) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1827))).get ([a61] : List (PortOrder.Rule (edge g1827))).get 28 14 (by decide) (by decide) (by decide)

def g1836p6 : Rule (edge g1836) :=
  labelled_rule g1836 g1837 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg1837) (by exact @boundg3) (by decide) (by decide)

def g1840p2 : Rule (edge g1840) :=
  labelled_rule g1840 g1842 g26 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 3 (by exact @boundg1842) (by exact @boundg26) (by decide) (by decide)

theorem boundg1853 : Universal (edge g1853) 6 :=
  LeafCertificates.relabel g1853 g1398 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg1398) (by decide)

def g1855p2 : Rule (edge g1855) :=
  labelled_rule g1855 g1842 g24 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3]).get
    4 2 (by exact @boundg1842) (by exact @boundg24) (by decide) (by decide)

theorem boundg1856 : Universal (edge g1856) 6 :=
  LeafCertificates.relabel g1856 g1660 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg1660) (by decide)

def g1858p7 : Rule (edge g1858) :=
  labelled_rule g1858 g3 g1859 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg3) (by exact @boundg1859) (by decide) (by decide)

def g1870p6 : Rule (edge g1870) :=
  labelled_rule g1870 g1871 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg1871) (by exact @boundg3) (by decide) (by decide)

def g1874p6 : Rule (edge g1874) :=
  labelled_rule g1874 g1875 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg1875) (by exact @boundg3) (by decide) (by decide)

def g1879p7 : Rule (edge g1879) :=
  labelled_rule g1879 g1880 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg1880) (by exact @boundg3) (by decide) (by decide)

theorem boundg1881 : Universal (edge g1881) 12 :=
  combine_pieces g1881 g1265 g1882 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @boundg1265) (by exact @boundg1882) (by decide) (by decide)

def g1893p0 : Rule (edge g1893) :=
  labelled_rule g1893 g1894 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg1894) (by exact @boundg3) (by decide) (by decide)

theorem boundg1900 : Universal (edge g1900) 10 :=
  combine_pieces g1900 g1270 g1901 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4]).get
    8 5 (by exact @boundg1270) (by exact @boundg1901) (by decide) (by decide)

theorem boundg1904 : Universal (edge g1904) 11 :=
  combine_pieces g1904 g1270 g1905 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5]).get
    8 6 (by exact @boundg1270) (by exact @boundg1905) (by decide) (by decide)

theorem boundg1906 : Universal (edge g1906) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1906))).get ([a63, a64] : List (PortOrder.Rule (edge g1906))).get 28 14 (by decide) (by decide) (by decide)

def g1911p0 : Rule (edge g1911) :=
  labelled_rule g1911 g3 g1912 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg3) (by exact @boundg1912) (by decide) (by decide)

theorem boundg1915 : Universal (edge g1915) 15 :=
  LeafCertificates.relabel g1915 g1912 ([0, 7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg1912) (by decide)

def g1916p1 : Rule (edge g1916) :=
  labelled_rule g1916 g1917 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg1917) (by exact @boundg3) (by decide) (by decide)

theorem boundg1919 : Universal (edge g1919) 16 :=
  combine_pieces g1919 g1920 g1914 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    13 8 (by exact @boundg1920) (by exact @boundg1914) (by decide) (by decide)

theorem boundg1929 : Universal (edge g1929) 21 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1929))).get ([a65, a66] : List (PortOrder.Rule (edge g1929))).get 21 10 (by decide) (by decide) (by decide)

def g1932p0 : Rule (edge g1932) :=
  labelled_rule g1932 g3 g1935 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1935) (by decide) (by decide)

theorem boundg1938 : Universal (edge g1938) 28 :=
  ScoreSeed.by_scores ([g1938p1, g1938p0] : List (Rule (edge g1938))).get 28 13 16 (by decide) middle266

theorem boundg1944 : Universal (edge g1944) 20 :=
  by_window ([g1944p0, g1944p2] : List (Rule (edge g1944))).get 20 0 10 (by decide) (by decide)

theorem boundg1947 : Universal (edge g1947) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1947))).get ([a67, a68] : List (PortOrder.Rule (edge g1947))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg1951 : Universal (edge g1951) 26 :=
  ScoreSeed.by_scores ([g1951p1, g1951p2] : List (Rule (edge g1951))).get 26 11 14 (by decide) middle267

def g1955p1 : Rule (edge g1955) :=
  labelled_rule g1955 g1957 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg1957) (by exact @boundg3) (by decide) (by decide)

theorem boundg1959 : Universal (edge g1959) 15 :=
  ScoreSeed.by_scores ([g1959p0, g1959p4, g1959p3] : List (Rule (edge g1959))).get 15 6 7 (by decide) middle269

def g1965p0 : Rule (edge g1965) :=
  labelled_rule g1965 g13 g1350 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg13) (by exact @boundg1350) (by decide) (by decide)

theorem boundg1966 : Universal (edge g1966) 5 :=
  LeafCertificates.relabel g1966 g1901 ([1, 2, 3, 4, 0]).get true (by decide) (by decide) (by exact @boundg1901) (by decide)

noncomputable def a69 : PortOrder.Rule (edge g1963) :=
  PortOrder.labelled g1963 (PortOrder.four 2 0 7 0) (PortOrder.four 2 0 8 0) (PortOrder.four 9 0 8 0)
    (PortOrder.forests g38 g3 g1967 g3) (PortOrder.four_bounds g38 g3 g1967 g3 (by exact @boundg38) (by exact @boundg3) (by exact @boundg1967) (by exact @boundg3))
    a69roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1963.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g38 g3 g1967 g3) p)) (a69roles e.1) (a69roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g1969p1 : Rule (edge g1969) :=
  labelled_rule g1969 g1970 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg1970) (by exact @boundg3) (by decide) (by decide)

def g1973p0 : Rule (edge g1973) :=
  labelled_rule g1973 g13 g1901 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg13) (by exact @boundg1901) (by decide) (by decide)

theorem boundg1976 : Universal (edge g1976) 15 :=
  combine_pieces g1976 g726 g1930 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 9 (by exact @boundg726) (by exact @boundg1930) (by decide) (by decide)

theorem boundg1979 : Universal (edge g1979) 8 :=
  combine_pieces g1979 g11 g1350 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg11) (by exact @boundg1350) (by decide) (by decide)

theorem boundg1980 : Universal (edge g1980) 12 :=
  combine_pieces g1980 g1981 g13 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 1 (by exact @boundg1981) (by exact @boundg13) (by decide) (by decide)

noncomputable def site215330812v1 : LeafCertificates.Entry :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,1,false,0,LeafCertificates.tail PortBatch.entry215330812.tree 1 false g1984 17 0
    (by exact @PortBatch.case215330812) (by exact @boundg1984) (by decide) {1,0,2,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215330812v2 : LeafCertificates.Entry :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,2,true,3,LeafCertificates.tail PortBatch.entry215330812.tree 2 true g1985 20 3
    (by exact @PortBatch.case215330812) (by exact @boundg1985) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1987 : Universal (edge g1987) 22 :=
  combine_pieces g1987 g1988 g26 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg1988) (by exact @boundg26) (by decide) (by decide)

def g1992p1 : Rule (edge g1992) :=
  labelled_rule g1992 g3 g1993 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg1993) (by decide) (by decide)

def g1996p1 : Rule (edge g1996) :=
  labelled_rule g1996 g3 g1997 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg3) (by exact @boundg1997) (by decide) (by decide)

def g2010p0 : Rule (edge g2010) :=
  labelled_rule g2010 g2011 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg2011) (by exact @boundg3) (by decide) (by decide)

theorem boundg2012 : Universal (edge g2012) 28 :=
  by_window ([g2012p8] : List (Rule (edge g2012))).get 28 0 14 (by decide) (by decide)

noncomputable def site215330815v1 : LeafCertificates.Entry :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,1,false,0,LeafCertificates.tail PortBatch.entry215330815.tree 1 false g2015 17 0
    (by exact @PortBatch.case215330815) (by exact @boundg2015) (by decide) {1,0,2,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215330815v2 : LeafCertificates.Entry :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,2,true,3,LeafCertificates.tail PortBatch.entry215330815.tree 2 true g2016 20 3
    (by exact @PortBatch.case215330815) (by exact @boundg2016) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2019 : Universal (edge g2019) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2019))).get ([a76] : List (PortOrder.Rule (edge g2019))).get 22 11 (by decide) (by decide) (by decide)

def g2025p1 : Rule (edge g2025) :=
  labelled_rule g2025 g3 g2027 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg2027) (by decide) (by decide)

def g2028p2 : Rule (edge g2028) :=
  labelled_rule g2028 g2030 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    18 0 (by exact @boundg2030) (by exact @boundg3) (by decide) (by decide)

def g2033p1 : Rule (edge g2033) :=
  labelled_rule g2033 g3 g2034 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg3) (by exact @boundg2034) (by decide) (by decide)

theorem boundg2036 : Universal (edge g2036) 14 :=
  by_window ([g2036p4] : List (Rule (edge g2036))).get 14 7 0 (by decide) (by decide)

theorem boundg2038 : Universal (edge g2038) 28 :=
  by_window ([g2038p8] : List (Rule (edge g2038))).get 28 0 14 (by decide) (by decide)

noncomputable def a80 : PortOrder.Rule (edge g2046) :=
  PortOrder.labelled g2046 (PortOrder.four 0 2 9 0) (PortOrder.four 0 2 11 0) (PortOrder.four 0 11 11 0)
    (PortOrder.forests g3 g24 g2047 g3) (PortOrder.four_bounds g3 g24 g2047 g3 (by exact @boundg3) (by exact @boundg24) (by exact @boundg2047) (by exact @boundg3))
    a80roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2046.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g24 g2047 g3) p)) (a80roles e.1) (a80roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2049 : Universal (edge g2049) 14 :=
  combine_pieces g2049 g2050 g2051 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 6 (by exact @boundg2050) (by exact @boundg2051) (by decide) (by decide)

theorem boundg2053 : Universal (edge g2053) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2053))).get ([a81] : List (PortOrder.Rule (edge g2053))).get 22 11 (by decide) (by decide) (by decide)

noncomputable def a82 : PortOrder.Rule (edge g2056) :=
  PortOrder.labelled g2056 (PortOrder.four 0 7 4 0) (PortOrder.four 0 8 4 0) (PortOrder.four 0 8 11 0)
    (PortOrder.forests g3 g2057 g2058 g3) (PortOrder.four_bounds g3 g2057 g2058 g3 (by exact @boundg3) (by exact @boundg2057) (by exact @boundg2058) (by exact @boundg3))
    a82roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2056.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2057 g2058 g3) p)) (a82roles e.1) (a82roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2059 : Universal (edge g2059) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2059))).get ([a83] : List (PortOrder.Rule (edge g2059))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg2063 : Universal (edge g2063) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2063))).get ([a84] : List (PortOrder.Rule (edge g2063))).get 24 12 (by decide) (by decide) (by decide)

def g2065p0 : Rule (edge g2065) :=
  labelled_rule g2065 g2066 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg2066) (by exact @boundg3) (by decide) (by decide)

theorem boundg2070 : Universal (edge g2070) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2070))).get ([a85] : List (PortOrder.Rule (edge g2070))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def a86 : PortOrder.Rule (edge g2074) :=
  PortOrder.labelled g2074 (PortOrder.four 0 2 9 0) (PortOrder.four 0 2 11 0) (PortOrder.four 0 11 11 0)
    (PortOrder.forests g3 g24 g2075 g3) (PortOrder.four_bounds g3 g24 g2075 g3 (by exact @boundg3) (by exact @boundg24) (by exact @boundg2075) (by exact @boundg3))
    a86roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2074.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g24 g2075 g3) p)) (a86roles e.1) (a86roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2077 : Universal (edge g2077) 14 :=
  combine_pieces g2077 g2072 g2051 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 6 (by exact @boundg2072) (by exact @boundg2051) (by decide) (by decide)

def g2084p0 : Rule (edge g2084) :=
  labelled_rule g2084 g2085 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg2085) (by exact @boundg3) (by decide) (by decide)

theorem boundg2089 : Universal (edge g2089) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2089))).get ([a89] : List (PortOrder.Rule (edge g2089))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg2095 : Universal (edge g2095) 11 :=
  LeafCertificates.relabel g2095 g2075 ([0, 1, 2, 3, 4, 6, 5, 7, 8]).get false (by decide) (by decide) (by exact @boundg2075) (by decide)

theorem boundg2097 : Universal (edge g2097) 14 :=
  combine_pieces g2097 g2098 g2051 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 6 (by exact @boundg2098) (by exact @boundg2051) (by decide) (by decide)

noncomputable def a92 : PortOrder.Rule (edge g2100) :=
  PortOrder.labelled g2100 (PortOrder.four 0 8 3 0) (PortOrder.four 0 9 3 0) (PortOrder.four 0 9 11 0)
    (PortOrder.forests g3 g2101 g26 g3) (PortOrder.four_bounds g3 g2101 g26 g3 (by exact @boundg3) (by exact @boundg2101) (by exact @boundg26) (by exact @boundg3))
    a92roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2100.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2101 g26 g3) p)) (a92roles e.1) (a92roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a93 : PortOrder.Rule (edge g2103) :=
  PortOrder.labelled g2103 (PortOrder.four 0 9 3 0) (PortOrder.four 0 10 3 0) (PortOrder.four 0 10 12 0)
    (PortOrder.forests g3 g2104 g26 g3) (PortOrder.four_bounds g3 g2104 g26 g3 (by exact @boundg3) (by exact @boundg2104) (by exact @boundg26) (by exact @boundg3))
    a93roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2103.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2104 g26 g3) p)) (a93roles e.1) (a93roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2107 : Universal (edge g2107) 14 :=
  LeafCertificates.relabel g2107 g2085 ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 9, 8, 10, 11]).get false (by decide) (by decide) (by exact @boundg2085) (by decide)

theorem boundg2108 : Universal (edge g2108) 22 :=
  combine_pieces g2108 g2109 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    22 3 (by exact @boundg2109) (by exact @boundg26) (by decide) (by decide)

noncomputable def site224681313v0 : LeafCertificates.Entry :=
  ⟨"c16-224681313",PortBatch.entry224681313.tree,0,true,0,LeafCertificates.tail PortBatch.entry224681313.tree 0 true g2111 16 0
    (by exact @PortBatch.case224681313) (by exact @boundg2111) (by decide) {0,1,9,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2113 : Universal (edge g2113) 22 :=
  combine_pieces g2113 g2114 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg2114) (by exact @boundg26) (by decide) (by decide)

def g2115p1 : Rule (edge g2115) :=
  labelled_rule g2115 g3 g2116 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg2116) (by decide) (by decide)

theorem boundg2119 : Universal (edge g2119) 24 :=
  combine_pieces g2119 g2120 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2120) (by exact @boundg24) (by decide) (by decide)

theorem boundg2122 : Universal (edge g2122) 14 :=
  combine_pieces g2122 g2117 g2051 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 6 (by exact @boundg2117) (by exact @boundg2051) (by decide) (by decide)

def g2123p1 : Rule (edge g2123) :=
  labelled_rule g2123 g3 g2126 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg2126) (by decide) (by decide)

theorem boundg2131 : Universal (edge g2131) 7 :=
  combine_pieces g2131 g92 g1350 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3]).get
    4 4 (by exact @boundg92) (by exact @boundg1350) (by decide) (by decide)

noncomputable def site303733016v0 : LeafCertificates.Entry :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,0,false,3,LeafCertificates.tail PortBatch.entry303733016.tree 0 false g2132 20 3
    (by exact @PortBatch.case303733016) (by exact @boundg2132) (by decide) {0,1,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2137 : Universal (edge g2137) 20 :=
  combine_pieces g2137 g2138 g253 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 6 (by exact @boundg2138) (by exact @boundg253) (by decide) (by decide)

noncomputable def a97 : PortOrder.Rule (edge g2140) :=
  PortOrder.labelled g2140 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g3 g24 g2141 g3) (PortOrder.four_bounds g3 g24 g2141 g3 (by exact @boundg3) (by exact @boundg24) (by exact @boundg2141) (by exact @boundg3))
    a97roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2140.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g24 g2141 g3) p)) (a97roles e.1) (a97roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2146 : Universal (edge g2146) 13 :=
  combine_pieces g2146 g2147 g253 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @boundg2147) (by exact @boundg253) (by decide) (by decide)

def g2149p3 : Rule (edge g2149) :=
  labelled_rule g2149 g2150 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg2150) (by exact @boundg3) (by decide) (by decide)

def g2154p8 : Rule (edge g2154) :=
  labelled_rule g2154 g2155 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg2155) (by exact @boundg3) (by decide) (by decide)

def g2161p0 : Rule (edge g2161) :=
  labelled_rule g2161 g3 g2164 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @boundg3) (by exact @boundg2164) (by decide) (by decide)

theorem boundg2172 : Universal (edge g2172) 20 :=
  combine_pieces g2172 g2173 g253 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 6 (by exact @boundg2173) (by exact @boundg253) (by decide) (by decide)

theorem boundg2177 : Universal (edge g2177) 16 :=
  combine_pieces g2177 g2156 g2178 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 8 (by exact @boundg2156) (by exact @boundg2178) (by decide) (by decide)

theorem boundg2180 : Universal (edge g2180) 15 :=
  combine_pieces g2180 g2156 g2181 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 7 (by exact @boundg2156) (by exact @boundg2181) (by decide) (by decide)

theorem boundg2189 : Universal (edge g2189) 6 :=
  LeafCertificates.relabel g2189 g2051 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg2051) (by decide)

noncomputable def a100 : PortOrder.Rule (edge g2191) :=
  PortOrder.labelled g2191 (PortOrder.four 0 3 5 0) (PortOrder.four 0 3 6 0) (PortOrder.four 0 8 6 0)
    (PortOrder.forests g3 g26 g2192 g3) (PortOrder.four_bounds g3 g26 g2192 g3 (by exact @boundg3) (by exact @boundg26) (by exact @boundg2192) (by exact @boundg3))
    a100roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2191.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g26 g2192 g3) p)) (a100roles e.1) (a100roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2194 : Universal (edge g2194) 16 :=
  by_window ([g2194p1] : List (Rule (edge g2194))).get 16 0 8 (by decide) (by decide)

theorem boundg2196 : Universal (edge g2196) 17 :=
  combine_pieces g2196 g16 g2197 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 10 (by exact @boundg16) (by exact @boundg2197) (by decide) (by decide)

theorem boundg2198 : Universal (edge g2198) 22 :=
  combine_pieces g2198 g2199 g26 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg2199) (by exact @boundg26) (by decide) (by decide)

noncomputable def a102 : PortOrder.Rule (edge g2207) :=
  PortOrder.labelled g2207 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g3 g45 g2197 g3) (PortOrder.four_bounds g3 g45 g2197 g3 (by exact @boundg3) (by exact @boundg45) (by exact @boundg2197) (by exact @boundg3))
    a102roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2207.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g45 g2197 g3) p)) (a102roles e.1) (a102roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a103 : PortOrder.Rule (edge g2209) :=
  PortOrder.labelled g2209 (PortOrder.four 0 4 8 0) (PortOrder.four 0 4 10 0) (PortOrder.four 0 12 10 0)
    (PortOrder.forests g3 g48 g2197 g3) (PortOrder.four_bounds g3 g48 g2197 g3 (by exact @boundg3) (by exact @boundg48) (by exact @boundg2197) (by exact @boundg3))
    a103roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2209.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g48 g2197 g3) p)) (a103roles e.1) (a103roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site313765118v14 : LeafCertificates.Entry :=
  ⟨"c16-313765118",PortBatch.entry313765118.tree,14,true,12,LeafCertificates.tail PortBatch.entry313765118.tree 14 true g2210 28 12
    (by exact @PortBatch.case313765118) (by exact @boundg2210) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site313765118v15 : LeafCertificates.Entry :=
  ⟨"c16-313765118",PortBatch.entry313765118.tree,15,false,12,LeafCertificates.tail PortBatch.entry313765118.tree 15 false g2212 28 12
    (by exact @PortBatch.case313765118) (by exact @boundg2212) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2222 : Universal (edge g2222) 10 :=
  LeafCertificates.relabel g2222 g2197 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2197) (by decide)

noncomputable def a106 : PortOrder.Rule (edge g2224) :=
  PortOrder.labelled g2224 (PortOrder.four 0 6 4 0) (PortOrder.four 0 10 4 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g3 g2225 g2226 g3) (PortOrder.four_bounds g3 g2225 g2226 g3 (by exact @boundg3) (by exact @boundg2225) (by exact @boundg2226) (by exact @boundg3))
    a106roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2224.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2225 g2226 g3) p)) (a106roles e.1) (a106roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site313775104v4 : LeafCertificates.Entry :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,4,false,12,LeafCertificates.tail PortBatch.entry313775104.tree 4 false g2227 28 12
    (by exact @PortBatch.case313775104) (by exact @boundg2227) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site313775104v5 : LeafCertificates.Entry :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,5,false,12,LeafCertificates.tail PortBatch.entry313775104.tree 5 false g2227 28 12
    (by exact @PortBatch.case313775104) (by exact @boundg2227) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site313775104v6 : LeafCertificates.Entry :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,6,false,12,LeafCertificates.tail PortBatch.entry313775104.tree 6 false g2227 28 12
    (by exact @PortBatch.case313775104) (by exact @boundg2227) (by decide) {6,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2230 : Universal (edge g2230) 28 :=
  LeafCertificates.relabel g2230 g2227 ([0, 1, 2, 6, 7, 8, 9, 3, 4, 5, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg2227) (by decide)

noncomputable def a108 : PortOrder.Rule (edge g2234) :=
  PortOrder.labelled g2234 (PortOrder.four 0 10 3 0) (PortOrder.four 0 12 3 0) (PortOrder.four 0 12 13 0)
    (PortOrder.forests g3 g2235 g26 g3) (PortOrder.four_bounds g3 g2235 g26 g3 (by exact @boundg3) (by exact @boundg2235) (by exact @boundg26) (by exact @boundg3))
    a108roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2234.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2235 g26 g3) p)) (a108roles e.1) (a108roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2239 : Universal (edge g2239) 19 :=
  combine_pieces g2239 g2240 g1268 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 10 (by exact @boundg2240) (by exact @boundg1268) (by decide) (by decide)

noncomputable def site314065084v1 : LeafCertificates.Entry :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,1,false,3,LeafCertificates.tail PortBatch.entry314065084.tree 1 false g2242 20 3
    (by exact @PortBatch.case314065084) (by exact @boundg2242) (by decide) {1,0,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2254 : Universal (edge g2254) 24 :=
  ScoreSeed.by_scores ([g2254p2, g2254p1] : List (Rule (edge g2254))).get 24 10 14 (by decide) middle284

theorem boundg2259 : Universal (edge g2259) 18 :=
  combine_pieces g2259 g2260 g1270 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 8 (by exact @boundg2260) (by exact @boundg1270) (by decide) (by decide)

theorem boundg2264 : Universal (edge g2264) 8 :=
  LeafCertificates.relabel g2264 g2178 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg2178) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
