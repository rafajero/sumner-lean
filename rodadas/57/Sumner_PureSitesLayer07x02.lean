import Sumner_LeafCertificates
import Sumner_PureSites03
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x06
import Sumner_PureSitesLayer01x07
import Sumner_PureSitesLayer01x08
import Sumner_PureSitesLayer01x09
import Sumner_PureSitesLayer01x10
import Sumner_PureSitesLayer01x11
import Sumner_PureSitesLayer01x12
import Sumner_PureSitesLayer01x13
import Sumner_PureSitesLayer01x14
import Sumner_PureSitesLayer01x15
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer03x03
import Sumner_PureSitesLayer03x04
import Sumner_PureSitesLayer04x02
import Sumner_PureSitesLayer04x03
import Sumner_PureSitesLayer04x04
import Sumner_PureSitesLayer05x02
import Sumner_PureSitesLayer06x01
import Sumner_PureSitesLayer06x02
import Sumner_PureSitesLayer06x03

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g1663p9 : Rule (edge g1663) :=
  labelled_rule g1663 g3 g1665 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg3) (by exact @boundg1665) (by decide) (by decide)

def g1663p0 : Rule (edge g1663) :=
  labelled_rule g1663 g1666 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg1666) (by exact @boundg3) (by decide) (by decide)

theorem boundg1676 : Universal (edge g1676) 9 :=
  LeafCertificates.relabel g1676 g1426 ([0, 1, 2, 3, 4, 7, 6, 5, 8]).get false (by decide) (by decide) (by exact @boundg1426) (by decide)

theorem boundg1683 : Universal (edge g1683) 9 :=
  combine_pieces g1683 g1398 g1510 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    6 4 (by exact @boundg1398) (by exact @boundg1510) (by decide) (by decide)

theorem boundg1687 : Universal (edge g1687) 8 :=
  LeafCertificates.relabel g1687 g1457 ([4, 5, 3, 0, 1, 2]).get false (by decide) (by decide) (by exact @boundg1457) (by decide)

noncomputable def a32 : PortOrder.Rule (edge g1689) :=
  PortOrder.labelled g1689 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 9 0) (PortOrder.four 0 13 9 0)
    (PortOrder.forests g3 g1103 g1654 g3) (PortOrder.four_bounds g3 g1103 g1654 g3 (by exact @boundg3) (by exact @boundg1103) (by exact @boundg1654) (by exact @boundg3))
    a32roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1689.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1103 g1654 g3) p)) (a32roles e.1) (a32roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site125394306v14 : LeafCertificates.Entry :=
  ⟨"c16-125394306",PortBatch.entry125394306.tree,14,false,11,LeafCertificates.tail PortBatch.entry125394306.tree 14 false g1698 27 11
    (by exact @PortBatch.case125394306) (by exact @boundg1698) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125432633v1 : LeafCertificates.Entry :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,1,false,3,LeafCertificates.tail PortBatch.entry125432633.tree 1 false g1701 20 3
    (by exact @PortBatch.case125432633) (by exact @boundg1701) (by decide) {1,0,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125432633v2 : LeafCertificates.Entry :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,2,true,5,LeafCertificates.tail PortBatch.entry125432633.tree 2 true g1705 22 5
    (by exact @PortBatch.case125432633) (by exact @boundg1705) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1709 : Universal (edge g1709) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1709))).get ([a35] : List (PortOrder.Rule (edge g1709))).get 24 12 (by decide) (by decide) (by decide)

theorem boundg1711 : Universal (edge g1711) 28 :=
  by_window ([g1711p0] : List (Rule (edge g1711))).get 28 14 0 (by decide) (by decide)

noncomputable def site125432633v7 : LeafCertificates.Entry :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,7,true,4,LeafCertificates.tail PortBatch.entry125432633.tree 7 true g1715 22 4
    (by exact @PortBatch.case125432633) (by exact @boundg1715) (by decide) {7,6,8,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125432633v8 : LeafCertificates.Entry :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,8,false,9,LeafCertificates.tail PortBatch.entry125432633.tree 8 false g1716 26 9
    (by exact @PortBatch.case125432633) (by exact @boundg1716) (by decide) {8,7,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1721 : Universal (edge g1721) 28 :=
  by_window ([g1721p0] : List (Rule (edge g1721))).get 28 14 0 (by decide) (by decide)

noncomputable def a38 : PortOrder.Rule (edge g1725) :=
  PortOrder.labelled g1725 (PortOrder.four 0 4 7 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 11 8 0)
    (PortOrder.forests g3 g14 g1726 g3) (PortOrder.four_bounds g3 g14 g1726 g3 (by exact @boundg3) (by exact @boundg14) (by exact @boundg1726) (by exact @boundg3))
    a38roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1725.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g14 g1726 g3) p)) (a38roles e.1) (a38roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g1727p0 : Rule (edge g1727) :=
  labelled_rule g1727 g1728 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1728) (by exact @boundg3) (by decide) (by decide)

theorem boundg1731 : Universal (edge g1731) 19 :=
  combine_pieces g1731 g1732 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 6 (by exact @boundg1732) (by exact @boundg11) (by decide) (by decide)

def g1737p7 : Rule (edge g1737) :=
  labelled_rule g1737 g3 g1738 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg1738) (by decide) (by decide)

def g1743p8 : Rule (edge g1743) :=
  labelled_rule g1743 g3 g1744 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg1744) (by decide) (by decide)

noncomputable def site125432669v4 : LeafCertificates.Entry :=
  ⟨"c16-125432669",PortBatch.entry125432669.tree,4,true,11,LeafCertificates.tail PortBatch.entry125432669.tree 4 true g1747 27 11
    (by exact @PortBatch.case125432669) (by exact @boundg1747) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125432669v5 : LeafCertificates.Entry :=
  ⟨"c16-125432669",PortBatch.entry125432669.tree,5,true,11,LeafCertificates.tail PortBatch.entry125432669.tree 5 true g1747 27 11
    (by exact @PortBatch.case125432669) (by exact @boundg1747) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1750 : Universal (edge g1750) 22 :=
  LeafCertificates.relabel g1750 g1715 ([0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg1715) (by decide)

noncomputable def site125432669v8 : LeafCertificates.Entry :=
  ⟨"c16-125432669",PortBatch.entry125432669.tree,8,true,9,LeafCertificates.tail PortBatch.entry125432669.tree 8 true g1751 26 9
    (by exact @PortBatch.case125432669) (by exact @boundg1751) (by decide) {8,7,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1757p3 : Rule (edge g1757) :=
  labelled_rule g1757 g3 g1758 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg3) (by exact @boundg1758) (by decide) (by decide)

theorem boundg1762 : Universal (edge g1762) 8 :=
  LeafCertificates.relabel g1762 g1726 ([3, 2, 1, 0, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg1726) (by decide)

theorem boundg1763 : Universal (edge g1763) 14 :=
  combine_pieces g1763 g1764 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg1764) (by exact @boundg11) (by decide) (by decide)

def g1765p0 : Rule (edge g1765) :=
  labelled_rule g1765 g1766 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1766) (by exact @boundg3) (by decide) (by decide)

def g1776p3 : Rule (edge g1776) :=
  labelled_rule g1776 g3 g1777 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg1777) (by decide) (by decide)

theorem boundg1781 : Universal (edge g1781) 23 :=
  PortOrder.by_crossing ([g1781p4] : List (Rule (edge g1781))).get ([a52] : List (PortOrder.Rule (edge g1781))).get 23 11 (by decide) (by decide) (by decide)

noncomputable def site206679362v5 : LeafCertificates.Entry :=
  ⟨"c16-206679362",PortBatch.entry206679362.tree,5,true,11,LeafCertificates.tail PortBatch.entry206679362.tree 5 true g1785 27 11
    (by exact @PortBatch.case206679362) (by exact @boundg1785) (by decide) {5,4}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site206679362v6 : LeafCertificates.Entry :=
  ⟨"c16-206679362",PortBatch.entry206679362.tree,6,true,11,LeafCertificates.tail PortBatch.entry206679362.tree 6 true g1785 27 11
    (by exact @PortBatch.case206679362) (by exact @boundg1785) (by decide) {6,4}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1788 : Universal (edge g1788) 19 :=
  PortOrder.by_crossing ([g1788p4, g1788p0] : List (Rule (edge g1788))).get ([a55] : List (PortOrder.Rule (edge g1788))).get 19 9 (by decide) (by decide) (by decide)

theorem boundg1792 : Universal (edge g1792) 13 :=
  combine_pieces g1792 g1402 g1726 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 8 (by exact @boundg1402) (by exact @boundg1726) (by decide) (by decide)

def g1794p1 : Rule (edge g1794) :=
  labelled_rule g1794 g1795 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1795) (by exact @boundg3) (by decide) (by decide)

theorem boundg1799 : Universal (edge g1799) 22 :=
  combine_pieces g1799 g1800 g23 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    22 4 (by exact @boundg1800) (by exact @boundg23) (by decide) (by decide)

theorem boundg1801 : Universal (edge g1801) 24 :=
  combine_pieces g1801 g1802 g38 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    24 2 (by exact @boundg1802) (by exact @boundg38) (by decide) (by decide)

theorem boundg1803 : Universal (edge g1803) 26 :=
  LeafCertificates.relabel g1803 g1751 ([6, 0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 7, 9, 8]).get false (by decide) (by decide) (by exact @boundg1751) (by decide)

noncomputable def site206679362v15 : LeafCertificates.Entry :=
  ⟨"c16-206679362",PortBatch.entry206679362.tree,15,true,12,LeafCertificates.tail PortBatch.entry206679362.tree 15 true g1804 28 12
    (by exact @PortBatch.case206679362) (by exact @boundg1804) (by decide) {15,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1807 : Universal (edge g1807) 20 :=
  combine_pieces g1807 g1808 g101 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 6 (by exact @boundg1808) (by exact @boundg101) (by decide) (by decide)

theorem boundg1810 : Universal (edge g1810) 22 :=
  combine_pieces g1810 g1811 g92 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 4 (by exact @boundg1811) (by exact @boundg92) (by decide) (by decide)

theorem boundg1817 : Universal (edge g1817) 14 :=
  LeafCertificates.relabel g1817 g1795 ([0, 9, 6, 7, 8, 2, 3, 4, 5, 1, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @boundg1795) (by decide)

theorem boundg1825 : Universal (edge g1825) 14 :=
  combine_pieces g1825 g1402 g1826 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 9 (by exact @boundg1402) (by exact @boundg1826) (by decide) (by decide)

theorem boundg1829 : Universal (edge g1829) 22 :=
  LeafCertificates.relabel g1829 g1301 ([6, 0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 8, 7, 9]).get true (by decide) (by decide) (by exact @boundg1301) (by decide)

theorem boundg1833 : Universal (edge g1833) 26 :=
  LeafCertificates.relabel g1833 g1716 ([6, 0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 7, 9, 8]).get true (by decide) (by decide) (by exact @boundg1716) (by decide)

def g1840p0 : Rule (edge g1840) :=
  labelled_rule g1840 g3 g1841 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg1841) (by decide) (by decide)

theorem boundg1845 : Universal (edge g1845) 7 :=
  LeafCertificates.relabel g1845 g1074 ([2, 1, 0, 3, 4]).get true (by decide) (by decide) (by exact @boundg1074) (by decide)

theorem boundg1848 : Universal (edge g1848) 10 :=
  combine_pieces g1848 g1265 g1849 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 5 (by exact @boundg1265) (by exact @boundg1849) (by decide) (by decide)

def g1851p5 : Rule (edge g1851) :=
  labelled_rule g1851 g1852 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg1852) (by exact @boundg3) (by decide) (by decide)

theorem boundg1855 : Universal (edge g1855) 8 :=
  by_window ([g1855p2, g1855p5] : List (Rule (edge g1855))).get 8 4 0 (by decide) (by decide)

theorem boundg1864 : Universal (edge g1864) 12 :=
  combine_pieces g1864 g1326 g1841 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @boundg1326) (by exact @boundg1841) (by decide) (by decide)

theorem boundg1869 : Universal (edge g1869) 16 :=
  combine_pieces g1869 g1870 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3]).get
    16 6 (by exact @boundg1870) (by exact @boundg101) (by decide) (by decide)

theorem boundg1873 : Universal (edge g1873) 16 :=
  combine_pieces g1873 g1874 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3]).get
    16 6 (by exact @boundg1874) (by exact @boundg101) (by decide) (by decide)

theorem boundg1879 : Universal (edge g1879) 20 :=
  ScoreSeed.by_scores ([g1879p7, g1879p1] : List (Rule (edge g1879))).get 20 9 11 (by decide) middle259

theorem boundg1886 : Universal (edge g1886) 7 :=
  LeafCertificates.relabel g1886 g1841 ([5, 0, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @boundg1841) (by decide)

theorem boundg1892 : Universal (edge g1892) 16 :=
  combine_pieces g1892 g1893 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @boundg1893) (by exact @boundg69) (by decide) (by decide)

theorem boundg1899 : Universal (edge g1899) 20 :=
  by_window ([g1899p0] : List (Rule (edge g1899))).get 20 0 10 (by decide) (by decide)

theorem boundg1903 : Universal (edge g1903) 22 :=
  by_window ([g1903p0] : List (Rule (edge g1903))).get 22 0 11 (by decide) (by decide)

theorem boundg1911 : Universal (edge g1911) 26 :=
  ScoreSeed.by_scores ([g1911p0, g1911p1] : List (Rule (edge g1911))).get 26 11 14 (by decide) middle262

theorem boundg1916 : Universal (edge g1916) 28 :=
  ScoreSeed.by_scores ([g1916p1, g1916p0] : List (Rule (edge g1916))).get 28 13 15 (by decide) middle263

theorem boundg1925 : Universal (edge g1925) 10 :=
  combine_pieces g1925 g1926 g1927 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 5 (by exact @boundg1926) (by exact @boundg1927) (by decide) (by decide)

noncomputable def site215010824v11 : LeafCertificates.Entry :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,11,false,2,LeafCertificates.tail PortBatch.entry215010824.tree 11 false g1928 21 2
    (by exact @PortBatch.case215010824) (by exact @boundg1928) (by decide) {11,10,12,13,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215010824v12 : LeafCertificates.Entry :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,12,true,12,LeafCertificates.tail PortBatch.entry215010824.tree 12 true g1932 28 12
    (by exact @PortBatch.case215010824) (by exact @boundg1932) (by decide) {12,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215010824v13 : LeafCertificates.Entry :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,13,true,12,LeafCertificates.tail PortBatch.entry215010824.tree 13 true g1932 28 12
    (by exact @PortBatch.case215010824) (by exact @boundg1932) (by decide) {13,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215010824v14 : LeafCertificates.Entry :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,14,true,12,LeafCertificates.tail PortBatch.entry215010824.tree 14 true g1932 28 12
    (by exact @PortBatch.case215010824) (by exact @boundg1932) (by decide) {14,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215011848v3 : LeafCertificates.Entry :=
  ⟨"c16-215011848",PortBatch.entry215011848.tree,3,true,1,LeafCertificates.tail PortBatch.entry215011848.tree 3 true g1943 20 1
    (by exact @PortBatch.case215011848) (by exact @boundg1943) (by decide) {3,2,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215011848v8 : LeafCertificates.Entry :=
  ⟨"c16-215011848",PortBatch.entry215011848.tree,8,false,9,LeafCertificates.tail PortBatch.entry215011848.tree 8 false g1950 26 9
    (by exact @PortBatch.case215011848) (by exact @boundg1950) (by decide) {8,7,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1955p2 : Rule (edge g1955) :=
  labelled_rule g1955 g3 g1958 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1958) (by decide) (by decide)

theorem boundg1965 : Universal (edge g1965) 6 :=
  by_window ([g1965p0, g1965p2, g1965p3] : List (Rule (edge g1965))).get 6 0 3 (by decide) (by decide)

theorem boundg1972 : Universal (edge g1972) 13 :=
  combine_pieces g1972 g1973 g593 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg1973) (by exact @boundg593) (by decide) (by decide)

theorem boundg1978 : Universal (edge g1978) 16 :=
  by_window ([g1978p0, g1978p3] : List (Rule (edge g1978))).get 16 0 8 (by decide) (by decide)

theorem boundg1991 : Universal (edge g1991) 13 :=
  combine_pieces g1991 g1992 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 6 (by exact @boundg1992) (by exact @boundg101) (by decide) (by decide)

theorem boundg1995 : Universal (edge g1995) 24 :=
  combine_pieces g1995 g1996 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg1996) (by exact @boundg24) (by decide) (by decide)

theorem boundg2006 : Universal (edge g2006) 9 :=
  combine_pieces g2006 g2007 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    8 2 (by exact @boundg2007) (by exact @boundg24) (by decide) (by decide)

noncomputable def a74 : PortOrder.Rule (edge g2009) :=
  PortOrder.labelled g2009 (PortOrder.four 0 3 8 0) (PortOrder.four 0 3 11 0) (PortOrder.four 0 11 11 0)
    (PortOrder.forests g3 g26 g2010 g3) (PortOrder.four_bounds g3 g26 g2010 g3 (by exact @boundg3) (by exact @boundg26) (by exact @boundg2010) (by exact @boundg3))
    a74roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2009.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g26 g2010 g3) p)) (a74roles e.1) (a74roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site215330815v3 : LeafCertificates.Entry :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,3,false,3,LeafCertificates.tail PortBatch.entry215330815.tree 3 false g2018 22 3
    (by exact @PortBatch.case215330815) (by exact @boundg2018) (by decide) {3,2,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2022 : Universal (edge g2022) 13 :=
  combine_pieces g2022 g1992 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 6 (by exact @boundg1992) (by exact @boundg11) (by decide) (by decide)

theorem boundg2024 : Universal (edge g2024) 22 :=
  combine_pieces g2024 g2025 g52 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inl 9, .inl 10, .inl 11]).get
    22 4 (by exact @boundg2025) (by exact @boundg52) (by decide) (by decide)

noncomputable def site215330815v11 : LeafCertificates.Entry :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,11,true,12,LeafCertificates.tail PortBatch.entry215330815.tree 11 true g2028 28 12
    (by exact @PortBatch.case215330815) (by exact @boundg2028) (by decide) {11,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215330815v12 : LeafCertificates.Entry :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,12,true,12,LeafCertificates.tail PortBatch.entry215330815.tree 12 true g2028 28 12
    (by exact @PortBatch.case215330815) (by exact @boundg2028) (by decide) {12,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2033p2 : Rule (edge g2033) :=
  labelled_rule g2033 g2035 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg2035) (by exact @boundg3) (by decide) (by decide)

theorem boundg2042 : Universal (edge g2042) 22 :=
  LeafCertificates.relabel g2042 g2018 ([7, 0, 3, 4, 5, 1, 2, 6, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg2018) (by decide)

theorem boundg2045 : Universal (edge g2045) 24 :=
  combine_pieces g2045 g2046 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2046) (by exact @boundg24) (by decide) (by decide)

theorem boundg2048 : Universal (edge g2048) 28 :=
  by_window ([g2048p1] : List (Rule (edge g2048))).get 28 0 14 (by decide) (by decide)

noncomputable def site224619413v9 : LeafCertificates.Entry :=
  ⟨"c16-224619413",PortBatch.entry224619413.tree,9,false,5,LeafCertificates.tail PortBatch.entry224619413.tree 9 false g2052 22 5
    (by exact @PortBatch.case224619413) (by exact @boundg2052) (by decide) {9,0,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2055 : Universal (edge g2055) 24 :=
  combine_pieces g2055 g2056 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2056) (by exact @boundg24) (by decide) (by decide)

noncomputable def site224619413v13 : LeafCertificates.Entry :=
  ⟨"c16-224619413",PortBatch.entry224619413.tree,13,false,6,LeafCertificates.tail PortBatch.entry224619413.tree 13 false g2062 24 6
    (by exact @PortBatch.case224619413) (by exact @boundg2062) (by decide) {13,0,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224619413v14 : LeafCertificates.Entry :=
  ⟨"c16-224619413",PortBatch.entry224619413.tree,14,true,12,LeafCertificates.tail PortBatch.entry224619413.tree 14 true g2065 28 12
    (by exact @PortBatch.case224619413) (by exact @boundg2065) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224619413v15 : LeafCertificates.Entry :=
  ⟨"c16-224619413",PortBatch.entry224619413.tree,15,true,12,LeafCertificates.tail PortBatch.entry224619413.tree 15 true g2065 28 12
    (by exact @PortBatch.case224619413) (by exact @boundg2065) (by decide) {15,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224619416v2 : LeafCertificates.Entry :=
  ⟨"c16-224619416",PortBatch.entry224619416.tree,2,true,3,LeafCertificates.tail PortBatch.entry224619416.tree 2 true g2069 22 3
    (by exact @PortBatch.case224619416) (by exact @boundg2069) (by decide) {2,1,3,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2073 : Universal (edge g2073) 24 :=
  combine_pieces g2073 g2074 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2074) (by exact @boundg24) (by decide) (by decide)

theorem boundg2076 : Universal (edge g2076) 28 :=
  by_window ([g2076p1] : List (Rule (edge g2076))).get 28 0 14 (by decide) (by decide)

theorem boundg2080 : Universal (edge g2080) 11 :=
  LeafCertificates.relabel g2080 g1451 ([2, 1, 0, 6, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg1451) (by decide)

noncomputable def a88 : PortOrder.Rule (edge g2082) :=
  PortOrder.labelled g2082 (PortOrder.four 0 8 3 0) (PortOrder.four 0 9 3 0) (PortOrder.four 0 9 11 0)
    (PortOrder.forests g3 g2083 g26 g3) (PortOrder.four_bounds g3 g2083 g26 g3 (by exact @boundg3) (by exact @boundg2083) (by exact @boundg26) (by exact @boundg3))
    a88roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2082.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2083 g26 g3) p)) (a88roles e.1) (a88roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site224619416v14 : LeafCertificates.Entry :=
  ⟨"c16-224619416",PortBatch.entry224619416.tree,14,true,12,LeafCertificates.tail PortBatch.entry224619416.tree 14 true g2084 28 12
    (by exact @PortBatch.case224619416) (by exact @boundg2084) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224619416v15 : LeafCertificates.Entry :=
  ⟨"c16-224619416",PortBatch.entry224619416.tree,15,true,12,LeafCertificates.tail PortBatch.entry224619416.tree 15 true g2084 28 12
    (by exact @PortBatch.case224619416) (by exact @boundg2084) (by decide) {15,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681309v2 : LeafCertificates.Entry :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,2,true,3,LeafCertificates.tail PortBatch.entry224681309.tree 2 true g2088 22 3
    (by exact @PortBatch.case224681309) (by exact @boundg2088) (by decide) {2,1,3,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2094 : Universal (edge g2094) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2094))).get ([a91] : List (PortOrder.Rule (edge g2094))).get 24 12 (by decide) (by decide) (by decide)

theorem boundg2096 : Universal (edge g2096) 28 :=
  by_window ([g2096p1] : List (Rule (edge g2096))).get 28 0 14 (by decide) (by decide)

theorem boundg2099 : Universal (edge g2099) 24 :=
  combine_pieces g2099 g2100 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2100) (by exact @boundg45) (by decide) (by decide)

theorem boundg2102 : Universal (edge g2102) 26 :=
  combine_pieces g2102 g2103 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inl 10, .inl 11, .inl 12, .inl 13]).get
    26 1 (by exact @boundg2103) (by exact @boundg13) (by decide) (by decide)

theorem boundg2106 : Universal (edge g2106) 28 :=
  by_window ([g2106p0] : List (Rule (edge g2106))).get 28 14 0 (by decide) (by decide)

theorem boundg2121 : Universal (edge g2121) 28 :=
  by_window ([g2121p1] : List (Rule (edge g2121))).get 28 0 14 (by decide) (by decide)

def g2123p0 : Rule (edge g2123) :=
  labelled_rule g2123 g2125 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg2125) (by exact @boundg3) (by decide) (by decide)

def g2129p1 : Rule (edge g2129) :=
  labelled_rule g2129 g3 g2130 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg2130) (by decide) (by decide)

noncomputable def site303733016v5 : LeafCertificates.Entry :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,5,true,12,LeafCertificates.tail PortBatch.entry303733016.tree 5 true g2140 28 12
    (by exact @PortBatch.case303733016) (by exact @boundg2140) (by decide) {5,4}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site303733016v6 : LeafCertificates.Entry :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,6,true,12,LeafCertificates.tail PortBatch.entry303733016.tree 6 true g2140 28 12
    (by exact @PortBatch.case303733016) (by exact @boundg2140) (by decide) {6,4}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site303733016v7 : LeafCertificates.Entry :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,7,true,12,LeafCertificates.tail PortBatch.entry303733016.tree 7 true g2140 28 12
    (by exact @PortBatch.case303733016) (by exact @boundg2140) (by decide) {7,4}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2145 : Universal (edge g2145) 22 :=
  ScoreSeed.by_scores ([g2145p0, g2145p3] : List (Rule (edge g2145))).get 22 9 12 (by decide) middle278

theorem boundg2152 : Universal (edge g2152) 15 :=
  combine_pieces g2152 g117 g2153 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    12 8 (by exact @boundg117) (by exact @boundg2153) (by decide) (by decide)

noncomputable def site303733016v11 : LeafCertificates.Entry :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,11,false,12,LeafCertificates.tail PortBatch.entry303733016.tree 11 false g2154 28 12
    (by exact @PortBatch.case303733016) (by exact @boundg2154) (by decide) {11,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site303733016v12 : LeafCertificates.Entry :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,12,false,12,LeafCertificates.tail PortBatch.entry303733016.tree 12 false g2154 28 12
    (by exact @PortBatch.case303733016) (by exact @boundg2154) (by decide) {12,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2162 : Universal (edge g2162) 14 :=
  combine_pieces g2162 g2163 g253 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 6 (by exact @boundg2163) (by exact @boundg253) (by decide) (by decide)

def g2165p8 : Rule (edge g2165) :=
  labelled_rule g2165 g2166 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg2166) (by exact @boundg3) (by decide) (by decide)

noncomputable def a98 : PortOrder.Rule (edge g2175) :=
  PortOrder.labelled g2175 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g3 g24 g2176 g3) (PortOrder.four_bounds g3 g24 g2176 g3 (by exact @boundg3) (by exact @boundg24) (by exact @boundg2176) (by exact @boundg3))
    a98roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2175.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g24 g2176 g3) p)) (a98roles e.1) (a98roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2179 : Universal (edge g2179) 28 :=
  ScoreSeed.by_scores ([g2179p8, g2179p2] : List (Rule (edge g2179))).get 28 13 16 (by decide) middle282

theorem boundg2186 : Universal (edge g2186) 11 :=
  LeafCertificates.relabel g2186 g2010 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2010) (by decide)

def g2187p8 : Rule (edge g2187) :=
  labelled_rule g2187 g2188 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg2188) (by exact @boundg3) (by decide) (by decide)

theorem boundg2190 : Universal (edge g2190) 18 :=
  combine_pieces g2190 g2191 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 8 (by exact @boundg2191) (by exact @boundg2) (by decide) (by decide)

noncomputable def site313765118v1 : LeafCertificates.Entry :=
  ⟨"c16-313765118",PortBatch.entry313765118.tree,1,false,2,LeafCertificates.tail PortBatch.entry313765118.tree 1 false g2193 19 2
    (by exact @PortBatch.case313765118) (by exact @boundg2193) (by decide) {1,0,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site313765118v7 : LeafCertificates.Entry :=
  ⟨"c16-313765118",PortBatch.entry313765118.tree,7,false,3,LeafCertificates.tail PortBatch.entry313765118.tree 7 false g2201 22 3
    (by exact @PortBatch.case313765118) (by exact @boundg2201) (by decide) {7,2,8,9,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2204 : Universal (edge g2204) 10 :=
  combine_pieces g2204 g253 g2205 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 6 (by exact @boundg253) (by exact @boundg2205) (by decide) (by decide)

theorem boundg2206 : Universal (edge g2206) 22 :=
  combine_pieces g2206 g2207 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    22 3 (by exact @boundg2207) (by exact @boundg44) (by decide) (by decide)

theorem boundg2208 : Universal (edge g2208) 26 :=
  combine_pieces g2208 g2209 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inl 13]).get
    26 1 (by exact @boundg2209) (by exact @boundg13) (by decide) (by decide)

theorem boundg2215 : Universal (edge g2215) 18 :=
  LeafCertificates.relabel g2215 g2191 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg2191) (by decide)

theorem boundg2217 : Universal (edge g2217) 19 :=
  combine_pieces g2217 g2218 g2219 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 10 (by exact @boundg2218) (by exact @boundg2219) (by decide) (by decide)

noncomputable def site313775104v2 : LeafCertificates.Entry :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,2,false,0,LeafCertificates.tail PortBatch.entry313775104.tree 2 false g2220 17 0
    (by exact @PortBatch.case313775104) (by exact @boundg2220) (by decide) {2,1,3,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2223 : Universal (edge g2223) 22 :=
  combine_pieces g2223 g2224 g26 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg2224) (by exact @boundg26) (by decide) (by decide)

noncomputable def site313775104v13 : LeafCertificates.Entry :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,13,true,12,LeafCertificates.tail PortBatch.entry313775104.tree 13 true g2234 28 12
    (by exact @PortBatch.case313775104) (by exact @boundg2234) (by decide) {13,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2238 : Universal (edge g2238) 28 :=
  LeafCertificates.relabel g2238 g2234 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 12]).get false (by decide) (by decide) (by exact @boundg2234) (by decide)

noncomputable def site314065084v2 : LeafCertificates.Entry :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,2,true,0,LeafCertificates.tail PortBatch.entry314065084.tree 2 true g2244 16 0
    (by exact @PortBatch.case314065084) (by exact @boundg2244) (by decide) {2,1,3,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2247p2 : Rule (edge g2247) :=
  labelled_rule g2247 g2248 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg2248) (by exact @boundg3) (by decide) (by decide)

theorem boundg2252 : Universal (edge g2252) 5 :=
  LeafCertificates.relabel g2252 g1927 ([4, 0, 2, 1, 3]).get false (by decide) (by decide) (by exact @boundg1927) (by decide)

noncomputable def site314065084v7 : LeafCertificates.Entry :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,7,false,6,LeafCertificates.tail PortBatch.entry314065084.tree 7 false g2253 24 6
    (by exact @PortBatch.case314065084) (by exact @boundg2253) (by decide) {7,2,8,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2258 : Universal (edge g2258) 14 :=
  LeafCertificates.relabel g2258 g2188 ([1, 0, 9, 8, 10, 11, 12, 13, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg2188) (by decide)

theorem boundg2263 : Universal (edge g2263) 20 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2263))).get ([a109] : List (PortOrder.Rule (edge g2263))).get 20 10 (by decide) (by decide) (by decide)

noncomputable def site314065084v12 : LeafCertificates.Entry :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,12,false,3,LeafCertificates.tail PortBatch.entry314065084.tree 12 false g2265 22 3
    (by exact @PortBatch.case314065084) (by exact @boundg2265) (by decide) {12,11,13,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314128340v0 : LeafCertificates.Entry :=
  ⟨"c16-314128340",PortBatch.entry314128340.tree,0,false,2,LeafCertificates.tail PortBatch.entry314128340.tree 0 false g2268 19 2
    (by exact @PortBatch.case314128340) (by exact @boundg2268) (by decide) {0,1,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2280 : Universal (edge g2280) 24 :=
  ScoreSeed.by_scores ([g2280p7, g2280p2] : List (Rule (edge g2280))).get 24 11 13 (by decide) middle286

noncomputable def site314128340v10 : LeafCertificates.Entry :=
  ⟨"c16-314128340",PortBatch.entry314128340.tree,10,true,0,LeafCertificates.tail PortBatch.entry314128340.tree 10 true g2286 18 0
    (by exact @PortBatch.case314128340) (by exact @boundg2286) (by decide) {10,0,11,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2288 : Universal (edge g2288) 22 :=
  LeafCertificates.relabel g2288 g2265 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 11]).get true (by decide) (by decide) (by exact @boundg2265) (by decide)

noncomputable def a111 : PortOrder.Rule (edge g2289) :=
  PortOrder.labelled g2289 (PortOrder.four 0 10 3 0) (PortOrder.four 0 12 3 0) (PortOrder.four 0 12 13 0)
    (PortOrder.forests g3 g2290 g26 g3) (PortOrder.four_bounds g3 g2290 g26 g3 (by exact @boundg3) (by exact @boundg2290) (by exact @boundg26) (by exact @boundg3))
    a111roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2289.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2290 g26 g3) p)) (a111roles e.1) (a111roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site314131412v0 : LeafCertificates.Entry :=
  ⟨"c16-314131412",PortBatch.entry314131412.tree,0,false,0,LeafCertificates.tail PortBatch.entry314131412.tree 0 false g2292 17 0
    (by exact @PortBatch.case314131412) (by exact @boundg2292) (by decide) {0,1,10,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2296 : Universal (edge g2296) 22 :=
  LeafCertificates.relabel g2296 g2025 ([1, 0, 8, 9, 10, 11, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg2025) (by decide)

def g2297p9 : Rule (edge g2297) :=
  labelled_rule g2297 g2299 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    18 0 (by exact @boundg2299) (by exact @boundg3) (by decide) (by decide)

theorem boundg2302 : Universal (edge g2302) 24 :=
  ScoreSeed.by_scores ([g2302p0, g2302p7] : List (Rule (edge g2302))).get 24 10 13 (by decide) middle288

theorem boundg2306 : Universal (edge g2306) 14 :=
  LeafCertificates.relabel g2306 g2125 ([5, 6, 10, 11, 12, 13, 9, 8, 0, 1, 2, 3, 4, 7]).get true (by decide) (by decide) (by exact @boundg2125) (by decide)

theorem boundg2309 : Universal (edge g2309) 22 :=
  combine_pieces g2309 g2310 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inl 11]).get
    22 3 (by exact @boundg2310) (by exact @boundg26) (by decide) (by decide)

theorem boundg2313 : Universal (edge g2313) 12 :=
  LeafCertificates.relabel g2313 g1992 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg1992) (by decide)

noncomputable def site314892748v3 : LeafCertificates.Entry :=
  ⟨"c16-314892748",PortBatch.entry314892748.tree,3,true,0,LeafCertificates.tail PortBatch.entry314892748.tree 3 true g2316 19 0
    (by exact @PortBatch.case314892748) (by exact @boundg2316) (by decide) {3,2,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2329 : Universal (edge g2329) 8 :=
  LeafCertificates.relabel g2329 g1175 ([5, 1, 2, 3, 0, 4, 6]).get false (by decide) (by decide) (by exact @boundg1175) (by decide)

def g2332p1 : Rule (edge g2332) :=
  labelled_rule g2332 g2334 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg2334) (by exact @boundg3) (by decide) (by decide)

theorem boundg2336 : Universal (edge g2336) 20 :=
  combine_pieces g2336 g2337 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inl 11]).get
    20 3 (by exact @boundg2337) (by exact @boundg26) (by decide) (by decide)

theorem boundg2349 : Universal (edge g2349) 16 :=
  ScoreSeed.by_scores ([g2349p6, g2349p1] : List (Rule (edge g2349))).get 16 6 8 (by decide) middle295

def g2355p6 : Rule (edge g2355) :=
  labelled_rule g2355 g3 g2359 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg2359) (by decide) (by decide)

noncomputable def site318015378v1 : LeafCertificates.Entry :=
  ⟨"c16-318015378",PortBatch.entry318015378.tree,1,false,0,LeafCertificates.tail PortBatch.entry318015378.tree 1 false g2365 18 0
    (by exact @PortBatch.case318015378) (by exact @boundg2365) (by decide) {1,0,2,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2371 : Universal (edge g2371) 14 :=
  LeafCertificates.relabel g2371 g1728 ([8, 11, 10, 13, 12, 1, 2, 3, 4, 0, 7, 6, 5, 9]).get false (by decide) (by decide) (by exact @boundg1728) (by decide)

noncomputable def site318015378v6 : LeafCertificates.Entry :=
  ⟨"c16-318015378",PortBatch.entry318015378.tree,6,false,12,LeafCertificates.tail PortBatch.entry318015378.tree 6 false g2372 28 12
    (by exact @PortBatch.case318015378) (by exact @boundg2372) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2376 : Universal (edge g2376) 28 :=
  LeafCertificates.relabel g2376 g2372 ([0, 1, 6, 7, 8, 9, 10, 2, 3, 4, 5, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg2372) (by decide)

theorem boundg2377 : Universal (edge g2377) 22 :=
  combine_pieces g2377 g2378 g92 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    22 4 (by exact @boundg2378) (by exact @boundg92) (by decide) (by decide)

theorem boundg2383 : Universal (edge g2383) 14 :=
  LeafCertificates.relabel g2383 g1766 ([13, 1, 2, 3, 4, 0, 7, 6, 5, 9, 8, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg1766) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
