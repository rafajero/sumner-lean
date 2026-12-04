import Sumner_LeafCertificates
import Sumner_PureSites03
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x06
import Sumner_PureSitesLayer01x07
import Sumner_PureSitesLayer01x10
import Sumner_PureSitesLayer01x11
import Sumner_PureSitesLayer01x12
import Sumner_PureSitesLayer01x13
import Sumner_PureSitesLayer01x14
import Sumner_PureSitesLayer01x15
import Sumner_PureSitesLayer01x16
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer03x03
import Sumner_PureSitesLayer03x04
import Sumner_PureSitesLayer04x03
import Sumner_PureSitesLayer05x02
import Sumner_PureSitesLayer05x03
import Sumner_PureSitesLayer06x03
import Sumner_PureSitesLayer07x02
import Sumner_PureSitesLayer07x03

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def site206683162v3 : LeafCertificates.Entry :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,3,false,5,LeafCertificates.tail PortBatch.entry206683162.tree 3 false g1810 22 5
    (by exact @PortBatch.case206683162) (by exact @boundg1810) (by decide) {3,2,4}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1815 : Universal (edge g1815) 8 :=
  LeafCertificates.relabel g1815 g1762 ([6, 5, 2, 1, 0, 4, 3]).get false (by decide) (by decide) (by exact @boundg1762) (by decide)

def g1816p1 : Rule (edge g1816) :=
  labelled_rule g1816 g3 g1817 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg1817) (by decide) (by decide)

def g1824p1 : Rule (edge g1824) :=
  labelled_rule g1824 g3 g1825 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg1825) (by decide) (by decide)

noncomputable def site206683162v12 : LeafCertificates.Entry :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,12,false,5,LeafCertificates.tail PortBatch.entry206683162.tree 12 false g1829 22 5
    (by exact @PortBatch.case206683162) (by exact @boundg1829) (by decide) {12,0,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site206683162v14 : LeafCertificates.Entry :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,14,false,9,LeafCertificates.tail PortBatch.entry206683162.tree 14 false g1833 26 9
    (by exact @PortBatch.case206683162) (by exact @boundg1833) (by decide) {14,13,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1834 : Universal (edge g1834) 28 :=
  LeafCertificates.relabel g1834 g1721 ([6, 0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg1721) (by decide)

theorem boundg1840 : Universal (edge g1840) 11 :=
  by_window ([g1840p0, g1840p2] : List (Rule (edge g1840))).get 11 0 3 (by decide) (by decide)

theorem boundg1844 : Universal (edge g1844) 12 :=
  combine_pieces g1844 g1265 g1845 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @boundg1265) (by exact @boundg1845) (by decide) (by decide)

theorem boundg1847 : Universal (edge g1847) 15 :=
  combine_pieces g1847 g1326 g1848 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 10 (by exact @boundg1326) (by exact @boundg1848) (by decide) (by decide)

theorem boundg1854 : Universal (edge g1854) 9 :=
  combine_pieces g1854 g1855 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    8 2 (by exact @boundg1855) (by exact @boundg24) (by decide) (by decide)

def g1863p1 : Rule (edge g1863) :=
  labelled_rule g1863 g3 g1864 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg1864) (by decide) (by decide)

theorem boundg1868 : Universal (edge g1868) 9 :=
  combine_pieces g1868 g1845 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    7 4 (by exact @boundg1845) (by exact @boundg14) (by decide) (by decide)

def g1866p0 : Rule (edge g1866) :=
  labelled_rule g1866 g1869 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg1869) (by exact @boundg3) (by decide) (by decide)

def g1872p0 : Rule (edge g1872) :=
  labelled_rule g1872 g1873 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg1873) (by exact @boundg3) (by decide) (by decide)

theorem boundg1877 : Universal (edge g1877) 11 :=
  combine_pieces g1877 g1845 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    7 6 (by exact @boundg1845) (by exact @boundg11) (by decide) (by decide)

theorem boundg1878 : Universal (edge g1878) 20 :=
  combine_pieces g1878 g1879 g92 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    20 4 (by exact @boundg1879) (by exact @boundg92) (by decide) (by decide)

theorem boundg1885 : Universal (edge g1885) 12 :=
  combine_pieces g1885 g1265 g1886 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6]).get
    8 7 (by exact @boundg1265) (by exact @boundg1886) (by decide) (by decide)

def g1889p7 : Rule (edge g1889) :=
  labelled_rule g1889 g1892 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg1892) (by exact @boundg3) (by decide) (by decide)

theorem boundg1898 : Universal (edge g1898) 20 :=
  combine_pieces g1898 g1899 g593 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 6 (by exact @boundg1899) (by exact @boundg593) (by decide) (by decide)

theorem boundg1902 : Universal (edge g1902) 22 :=
  combine_pieces g1902 g1903 g26 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg1903) (by exact @boundg26) (by decide) (by decide)

theorem boundg1910 : Universal (edge g1910) 26 :=
  combine_pieces g1910 g1911 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    26 1 (by exact @boundg1911) (by exact @boundg13) (by decide) (by decide)

noncomputable def site215010824v9 : LeafCertificates.Entry :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,9,true,12,LeafCertificates.tail PortBatch.entry215010824.tree 9 true g1916 28 12
    (by exact @PortBatch.case215010824) (by exact @boundg1916) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1924p1 : Rule (edge g1924) :=
  labelled_rule g1924 g1925 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg1925) (by exact @boundg3) (by decide) (by decide)

theorem boundg1955 : Universal (edge g1955) 27 :=
  ScoreSeed.by_scores ([g1955p1, g1955p2] : List (Rule (edge g1955))).get 27 12 15 (by decide) (PortOrder.turn_middle (D:=edge g1955) (E:=edge g1956) (by decide) middle268 (by decide))

theorem boundg1964 : Universal (edge g1964) 10 :=
  combine_pieces g1964 g593 g1965 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 6 (by exact @boundg593) (by exact @boundg1965) (by decide) (by decide)

def g1969p2 : Rule (edge g1969) :=
  labelled_rule g1969 g3 g1972 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg1972) (by decide) (by decide)

theorem boundg1977 : Universal (edge g1977) 16 :=
  combine_pieces g1977 g1978 g593 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @boundg1978) (by exact @boundg593) (by decide) (by decide)

noncomputable def a72 : PortOrder.Rule (edge g1990) :=
  PortOrder.labelled g1990 (PortOrder.four 0 11 2 0) (PortOrder.four 0 13 2 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g3 g1991 g24 g3) (PortOrder.four_bounds g3 g1991 g24 g3 (by exact @boundg3) (by exact @boundg1991) (by exact @boundg24) (by exact @boundg3))
    a72roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1990.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1991 g24 g3) p)) (a72roles e.1) (a72roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site215330812v10 : LeafCertificates.Entry :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,10,true,6,LeafCertificates.tail PortBatch.entry215330812.tree 10 true g1995 24 6
    (by exact @PortBatch.case215330812) (by exact @boundg1995) (by decide) {10,9,11,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2005p7 : Rule (edge g2005) :=
  labelled_rule g2005 g2006 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8]).get
    9 0 (by exact @boundg2006) (by exact @boundg3) (by decide) (by decide)

theorem boundg2009 : Universal (edge g2009) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2009))).get ([a74] : List (PortOrder.Rule (edge g2009))).get 24 12 (by decide) (by decide) (by decide)

noncomputable def a77 : PortOrder.Rule (edge g2021) :=
  PortOrder.labelled g2021 (PortOrder.four 0 11 2 0) (PortOrder.four 0 13 2 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g3 g2022 g24 g3) (PortOrder.four_bounds g3 g2022 g24 g3 (by exact @boundg3) (by exact @boundg2022) (by exact @boundg24) (by exact @boundg3))
    a77roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2021.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2022 g24 g3) p)) (a77roles e.1) (a77roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site215330815v9 : LeafCertificates.Entry :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,9,true,5,LeafCertificates.tail PortBatch.entry215330815.tree 9 true g2024 22 5
    (by exact @PortBatch.case215330815) (by exact @boundg2024) (by decide) {9,8,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215330815v10 : LeafCertificates.Entry :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,10,false,6,LeafCertificates.tail PortBatch.entry215330815.tree 10 false g1995 24 6
    (by exact @PortBatch.case215330815) (by exact @boundg1995) (by decide) {10,9,11,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2033 : Universal (edge g2033) 24 :=
  ScoreSeed.by_scores ([g2033p1, g2033p2] : List (Rule (edge g2033))).get 24 10 13 (by decide) middle276

noncomputable def site224619413v2 : LeafCertificates.Entry :=
  ⟨"c16-224619413",PortBatch.entry224619413.tree,2,true,3,LeafCertificates.tail PortBatch.entry224619413.tree 2 true g2042 22 3
    (by exact @PortBatch.case224619413) (by exact @boundg2042) (by decide) {2,1,3,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2044 : Universal (edge g2044) 13 :=
  LeafCertificates.relabel g2044 g2022 ([2, 1, 0, 6, 3, 4, 5, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg2022) (by decide)

noncomputable def site224619413v6 : LeafCertificates.Entry :=
  ⟨"c16-224619413",PortBatch.entry224619413.tree,6,true,6,LeafCertificates.tail PortBatch.entry224619413.tree 6 true g2045 24 6
    (by exact @PortBatch.case224619413) (by exact @boundg2045) (by decide) {6,1,7,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224619413v7 : LeafCertificates.Entry :=
  ⟨"c16-224619413",PortBatch.entry224619413.tree,7,false,12,LeafCertificates.tail PortBatch.entry224619413.tree 7 false g2048 28 12
    (by exact @PortBatch.case224619413) (by exact @boundg2048) (by decide) {7,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224619413v8 : LeafCertificates.Entry :=
  ⟨"c16-224619413",PortBatch.entry224619413.tree,8,false,12,LeafCertificates.tail PortBatch.entry224619413.tree 8 false g2048 28 12
    (by exact @PortBatch.case224619413) (by exact @boundg2048) (by decide) {8,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224619413v10 : LeafCertificates.Entry :=
  ⟨"c16-224619413",PortBatch.entry224619413.tree,10,true,6,LeafCertificates.tail PortBatch.entry224619413.tree 10 true g2055 24 6
    (by exact @PortBatch.case224619413) (by exact @boundg2055) (by decide) {10,9,11,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224619416v6 : LeafCertificates.Entry :=
  ⟨"c16-224619416",PortBatch.entry224619416.tree,6,true,6,LeafCertificates.tail PortBatch.entry224619416.tree 6 true g2073 24 6
    (by exact @PortBatch.case224619416) (by exact @boundg2073) (by decide) {6,1,7,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224619416v7 : LeafCertificates.Entry :=
  ⟨"c16-224619416",PortBatch.entry224619416.tree,7,false,12,LeafCertificates.tail PortBatch.entry224619416.tree 7 false g2076 28 12
    (by exact @PortBatch.case224619416) (by exact @boundg2076) (by decide) {7,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224619416v8 : LeafCertificates.Entry :=
  ⟨"c16-224619416",PortBatch.entry224619416.tree,8,false,12,LeafCertificates.tail PortBatch.entry224619416.tree 8 false g2076 28 12
    (by exact @PortBatch.case224619416) (by exact @boundg2076) (by decide) {8,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224619416v10 : LeafCertificates.Entry :=
  ⟨"c16-224619416",PortBatch.entry224619416.tree,10,false,6,LeafCertificates.tail PortBatch.entry224619416.tree 10 false g2055 24 6
    (by exact @PortBatch.case224619416) (by exact @boundg2055) (by decide) {10,9,11,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2079 : Universal (edge g2079) 11 :=
  combine_pieces g2079 g2080 g92 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 4 (by exact @boundg2080) (by exact @boundg92) (by decide) (by decide)

theorem boundg2082 : Universal (edge g2082) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2082))).get ([a88] : List (PortOrder.Rule (edge g2082))).get 24 12 (by decide) (by decide) (by decide)

theorem boundg2092 : Universal (edge g2092) 13 :=
  LeafCertificates.relabel g2092 g1991 ([2, 1, 0, 6, 3, 4, 5, 8, 7, 9, 10]).get true (by decide) (by decide) (by exact @boundg1991) (by decide)

theorem boundg2093 : Universal (edge g2093) 24 :=
  combine_pieces g2093 g2094 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2094) (by exact @boundg24) (by decide) (by decide)

noncomputable def site224681309v7 : LeafCertificates.Entry :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,7,false,12,LeafCertificates.tail PortBatch.entry224681309.tree 7 false g2096 28 12
    (by exact @PortBatch.case224681309) (by exact @boundg2096) (by decide) {7,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681309v8 : LeafCertificates.Entry :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,8,false,12,LeafCertificates.tail PortBatch.entry224681309.tree 8 false g2096 28 12
    (by exact @PortBatch.case224681309) (by exact @boundg2096) (by decide) {8,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681309v9 : LeafCertificates.Entry :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,9,false,7,LeafCertificates.tail PortBatch.entry224681309.tree 9 false g2099 24 7
    (by exact @PortBatch.case224681309) (by exact @boundg2099) (by decide) {9,0,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681309v10 : LeafCertificates.Entry :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,10,true,9,LeafCertificates.tail PortBatch.entry224681309.tree 10 true g2102 26 9
    (by exact @PortBatch.case224681309) (by exact @boundg2102) (by decide) {10,9,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681309v11 : LeafCertificates.Entry :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,11,false,12,LeafCertificates.tail PortBatch.entry224681309.tree 11 false g2106 28 12
    (by exact @PortBatch.case224681309) (by exact @boundg2106) (by decide) {11,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681313v7 : LeafCertificates.Entry :=
  ⟨"c16-224681313",PortBatch.entry224681313.tree,7,false,12,LeafCertificates.tail PortBatch.entry224681313.tree 7 false g2121 28 12
    (by exact @PortBatch.case224681313) (by exact @boundg2121) (by decide) {7,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681313v8 : LeafCertificates.Entry :=
  ⟨"c16-224681313",PortBatch.entry224681313.tree,8,false,12,LeafCertificates.tail PortBatch.entry224681313.tree 8 false g2121 28 12
    (by exact @PortBatch.case224681313) (by exact @boundg2121) (by decide) {8,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681313v10 : LeafCertificates.Entry :=
  ⟨"c16-224681313",PortBatch.entry224681313.tree,10,false,9,LeafCertificates.tail PortBatch.entry224681313.tree 10 false g2102 26 9
    (by exact @PortBatch.case224681313) (by exact @boundg2102) (by decide) {10,9,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2123 : Universal (edge g2123) 27 :=
  ScoreSeed.by_scores ([g2123p0, g2123p1] : List (Rule (edge g2123))).get 27 13 14 (by decide) (PortOrder.turn_middle (D:=edge g2123) (E:=edge g2124) (by decide) middle277 (by decide))

theorem boundg2129 : Universal (edge g2129) 22 :=
  by_window ([g2129p1] : List (Rule (edge g2129))).get 22 0 11 (by decide) (by decide)

theorem boundg2144 : Universal (edge g2144) 22 :=
  combine_pieces g2144 g2145 g92 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inl 9, .inl 10, .inl 11]).get
    22 4 (by exact @boundg2145) (by exact @boundg92) (by decide) (by decide)

def g2149p0 : Rule (edge g2149) :=
  labelled_rule g2149 g3 g2152 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @boundg3) (by exact @boundg2152) (by decide) (by decide)

def g2161p3 : Rule (edge g2161) :=
  labelled_rule g2161 g2162 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg2162) (by exact @boundg3) (by decide) (by decide)

theorem boundg2165 : Universal (edge g2165) 28 :=
  by_window ([g2165p8] : List (Rule (edge g2165))).get 28 14 0 (by decide) (by decide)

theorem boundg2175 : Universal (edge g2175) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2175))).get ([a98] : List (PortOrder.Rule (edge g2175))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site303733019v11 : LeafCertificates.Entry :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,11,true,12,LeafCertificates.tail PortBatch.entry303733019.tree 11 true g2179 28 12
    (by exact @PortBatch.case303733019) (by exact @boundg2179) (by decide) {11,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site303733019v12 : LeafCertificates.Entry :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,12,true,12,LeafCertificates.tail PortBatch.entry303733019.tree 12 true g2179 28 12
    (by exact @PortBatch.case303733019) (by exact @boundg2179) (by decide) {12,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def a99 : PortOrder.Rule (edge g2185) :=
  PortOrder.labelled g2185 (PortOrder.four 0 3 8 0) (PortOrder.four 0 3 11 0) (PortOrder.four 0 11 11 0)
    (PortOrder.forests g3 g26 g2186 g3) (PortOrder.four_bounds g3 g26 g2186 g3 (by exact @boundg3) (by exact @boundg26) (by exact @boundg2186) (by exact @boundg3))
    a99roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2185.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g26 g2186 g3) p)) (a99roles e.1) (a99roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2187 : Universal (edge g2187) 28 :=
  by_window ([g2187p8] : List (Rule (edge g2187))).get 28 14 0 (by decide) (by decide)

noncomputable def site313765118v0 : LeafCertificates.Entry :=
  ⟨"c16-313765118",PortBatch.entry313765118.tree,0,true,1,LeafCertificates.tail PortBatch.entry313765118.tree 0 true g2190 18 1
    (by exact @PortBatch.case313765118) (by exact @boundg2190) (by decide) {0,1,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2203p2 : Rule (edge g2203) :=
  labelled_rule g2203 g2204 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg2204) (by exact @boundg3) (by decide) (by decide)

noncomputable def site313765118v12 : LeafCertificates.Entry :=
  ⟨"c16-313765118",PortBatch.entry313765118.tree,12,true,4,LeafCertificates.tail PortBatch.entry313765118.tree 12 true g2206 22 4
    (by exact @PortBatch.case313765118) (by exact @boundg2206) (by decide) {12,11,13,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site313765118v13 : LeafCertificates.Entry :=
  ⟨"c16-313765118",PortBatch.entry313765118.tree,13,false,9,LeafCertificates.tail PortBatch.entry313765118.tree 13 false g2208 26 9
    (by exact @PortBatch.case313765118) (by exact @boundg2208) (by decide) {13,12,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2214 : Universal (edge g2214) 18 :=
  combine_pieces g2214 g2215 g2216 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 8 (by exact @boundg2215) (by exact @boundg2216) (by decide) (by decide)

noncomputable def site313775104v1 : LeafCertificates.Entry :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,1,true,2,LeafCertificates.tail PortBatch.entry313775104.tree 1 true g2217 19 2
    (by exact @PortBatch.case313775104) (by exact @boundg2217) (by decide) {1,0,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site313775104v3 : LeafCertificates.Entry :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,3,true,3,LeafCertificates.tail PortBatch.entry313775104.tree 3 true g2223 22 3
    (by exact @PortBatch.case313775104) (by exact @boundg2223) (by decide) {3,2,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2229 : Universal (edge g2229) 22 :=
  LeafCertificates.relabel g2229 g2223 ([0, 1, 2, 6, 7, 8, 9, 3, 4, 5, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg2223) (by decide)

theorem boundg2233 : Universal (edge g2233) 26 :=
  LeafCertificates.relabel g2233 g2208 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14]).get true (by decide) (by decide) (by exact @boundg2208) (by decide)

noncomputable def site313775104v15 : LeafCertificates.Entry :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,15,true,12,LeafCertificates.tail PortBatch.entry313775104.tree 15 true g2238 28 12
    (by exact @PortBatch.case313775104) (by exact @boundg2238) (by decide) {15,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2246 : Universal (edge g2246) 22 :=
  LeafCertificates.relabel g2246 g2145 ([1, 0, 8, 9, 10, 11, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg2145) (by decide)

theorem boundg2251 : Universal (edge g2251) 8 :=
  combine_pieces g2251 g52 g2252 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inr 2, .inr 3, .inr 4]).get
    4 5 (by exact @boundg52) (by exact @boundg2252) (by decide) (by decide)

def g2257p2 : Rule (edge g2257) :=
  labelled_rule g2257 g2258 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg2258) (by exact @boundg3) (by decide) (by decide)

theorem boundg2262 : Universal (edge g2262) 20 :=
  combine_pieces g2262 g2263 g253 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    20 6 (by exact @boundg2263) (by exact @boundg253) (by decide) (by decide)

theorem boundg2279 : Universal (edge g2279) 24 :=
  combine_pieces g2279 g2280 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2280) (by exact @boundg24) (by decide) (by decide)

noncomputable def site314128340v11 : LeafCertificates.Entry :=
  ⟨"c16-314128340",PortBatch.entry314128340.tree,11,false,3,LeafCertificates.tail PortBatch.entry314128340.tree 11 false g2288 22 3
    (by exact @PortBatch.case314128340) (by exact @boundg2288) (by decide) {11,10,12,13,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2289 : Universal (edge g2289) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2289))).get ([a111] : List (PortOrder.Rule (edge g2289))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg2295 : Universal (edge g2295) 22 :=
  combine_pieces g2295 g2296 g26 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg2296) (by exact @boundg26) (by decide) (by decide)

theorem boundg2297 : Universal (edge g2297) 28 :=
  ScoreSeed.by_scores ([g2297p2, g2297p9] : List (Rule (edge g2297))).get 28 10 14 (by decide) middle287

theorem boundg2301 : Universal (edge g2301) 24 :=
  combine_pieces g2301 g2302 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2302) (by exact @boundg24) (by decide) (by decide)

def g2305p2 : Rule (edge g2305) :=
  labelled_rule g2305 g3 g2306 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg2306) (by decide) (by decide)

theorem boundg2308 : Universal (edge g2308) 20 :=
  LeafCertificates.relabel g2308 g2263 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg2263) (by decide)

noncomputable def site314131412v11 : LeafCertificates.Entry :=
  ⟨"c16-314131412",PortBatch.entry314131412.tree,11,false,3,LeafCertificates.tail PortBatch.entry314131412.tree 11 false g2309 22 3
    (by exact @PortBatch.case314131412) (by exact @boundg2309) (by decide) {11,10,12,13,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2312 : Universal (edge g2312) 12 :=
  combine_pieces g2312 g2313 g92 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 4 (by exact @boundg2313) (by exact @boundg92) (by decide) (by decide)

def g2326p1 : Rule (edge g2326) :=
  labelled_rule g2326 g3 g2329 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg3) (by exact @boundg2329) (by decide) (by decide)

theorem boundg2332 : Universal (edge g2332) 18 :=
  ScoreSeed.by_scores ([g2332p1, g2332p2] : List (Rule (edge g2332))).get 18 8 10 (by decide) (PortOrder.turn_middle (D:=edge g2332) (E:=edge g2333) (by decide) middle292 (by decide))

noncomputable def site314892748v11 : LeafCertificates.Entry :=
  ⟨"c16-314892748",PortBatch.entry314892748.tree,11,false,1,LeafCertificates.tail PortBatch.entry314892748.tree 11 false g2336 20 1
    (by exact @PortBatch.case314892748) (by exact @boundg2336) (by decide) {11,10,12,13,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2348 : Universal (edge g2348) 16 :=
  combine_pieces g2348 g2349 g593 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @boundg2349) (by exact @boundg593) (by decide) (by decide)

theorem boundg2355 : Universal (edge g2355) 16 :=
  ScoreSeed.by_scores ([g2355p5, g2355p6] : List (Rule (edge g2355))).get 16 7 8 (by decide) (PortOrder.turn_middle (D:=edge g2355) (E:=edge g2356) (by decide) middle297 (by decide))

def g2370p1 : Rule (edge g2370) :=
  labelled_rule g2370 g3 g2371 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg2371) (by decide) (by decide)

noncomputable def site318015378v11 : LeafCertificates.Entry :=
  ⟨"c16-318015378",PortBatch.entry318015378.tree,11,false,12,LeafCertificates.tail PortBatch.entry318015378.tree 11 false g2376 28 12
    (by exact @PortBatch.case318015378) (by exact @boundg2376) (by decide) {11,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site318015378v12 : LeafCertificates.Entry :=
  ⟨"c16-318015378",PortBatch.entry318015378.tree,12,false,5,LeafCertificates.tail PortBatch.entry318015378.tree 12 false g2377 22 5
    (by exact @PortBatch.case318015378) (by exact @boundg2377) (by decide) {12,0,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2382p1 : Rule (edge g2382) :=
  labelled_rule g2382 g3 g2383 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg2383) (by decide) (by decide)

noncomputable def site320019001v2 : LeafCertificates.Entry :=
  ⟨"c16-320019001",PortBatch.entry320019001.tree,2,false,5,LeafCertificates.tail PortBatch.entry320019001.tree 2 false g2386 22 5
    (by exact @PortBatch.case320019001) (by exact @boundg2386) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320019001v3 : LeafCertificates.Entry :=
  ⟨"c16-320019001",PortBatch.entry320019001.tree,3,true,6,LeafCertificates.tail PortBatch.entry320019001.tree 3 true g2388 24 6
    (by exact @PortBatch.case320019001) (by exact @boundg2388) (by decide) {3,2,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def a117 : PortOrder.Rule (edge g2390) :=
  PortOrder.labelled g2390 (PortOrder.four 0 11 2 0) (PortOrder.four 0 13 2 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g3 g2391 g24 g3) (PortOrder.four_bounds g3 g2391 g24 g3 (by exact @boundg3) (by exact @boundg2391) (by exact @boundg24) (by exact @boundg3))
    a117roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2390.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2391 g24 g3) p)) (a117roles e.1) (a117roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2394 : Universal (edge g2394) 28 :=
  by_window ([g2394p1] : List (Rule (edge g2394))).get 28 14 0 (by decide) (by decide)

theorem boundg2396 : Universal (edge g2396) 22 :=
  LeafCertificates.relabel g2396 g2386 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2386) (by decide)

theorem boundg2397 : Universal (edge g2397) 24 :=
  LeafCertificates.relabel g2397 g2388 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2388) (by decide)

noncomputable def site320019001v13 : LeafCertificates.Entry :=
  ⟨"c16-320019001",PortBatch.entry320019001.tree,13,true,6,LeafCertificates.tail PortBatch.entry320019001.tree 13 true g2399 24 6
    (by exact @PortBatch.case320019001) (by exact @boundg2399) (by decide) {13,0,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2403 : Universal (edge g2403) 24 :=
  combine_pieces g2403 g2404 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2404) (by exact @boundg24) (by decide) (by decide)

noncomputable def site320019028v4 : LeafCertificates.Entry :=
  ⟨"c16-320019028",PortBatch.entry320019028.tree,4,true,11,LeafCertificates.tail PortBatch.entry320019028.tree 4 true g2406 27 11
    (by exact @PortBatch.case320019028) (by exact @boundg2406) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320019028v5 : LeafCertificates.Entry :=
  ⟨"c16-320019028",PortBatch.entry320019028.tree,5,true,11,LeafCertificates.tail PortBatch.entry320019028.tree 5 true g2406 27 11
    (by exact @PortBatch.case320019028) (by exact @boundg2406) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2409 : Universal (edge g2409) 24 :=
  combine_pieces g2409 g2410 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2410) (by exact @boundg24) (by decide) (by decide)

theorem boundg2411 : Universal (edge g2411) 28 :=
  by_window ([g2411p1] : List (Rule (edge g2411))).get 28 14 0 (by decide) (by decide)

theorem boundg2414 : Universal (edge g2414) 27 :=
  LeafCertificates.relabel g2414 g2406 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2406) (by decide)

noncomputable def site320019029v3 : LeafCertificates.Entry :=
  ⟨"c16-320019029",PortBatch.entry320019029.tree,3,false,6,LeafCertificates.tail PortBatch.entry320019029.tree 3 false g2388 24 6
    (by exact @PortBatch.case320019029) (by exact @boundg2388) (by decide) {3,2,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2420 : Universal (edge g2420) 13 :=
  combine_pieces g2420 g2080 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg2080) (by exact @boundg11) (by decide) (by decide)

theorem boundg2421 : Universal (edge g2421) 24 :=
  combine_pieces g2421 g2422 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2422) (by exact @boundg24) (by decide) (by decide)

def g2424p1 : Rule (edge g2424) :=
  labelled_rule g2424 g2425 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg2425) (by exact @boundg3) (by decide) (by decide)

theorem boundg2428 : Universal (edge g2428) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2428))).get ([a124] : List (PortOrder.Rule (edge g2428))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site320019029v13 : LeafCertificates.Entry :=
  ⟨"c16-320019029",PortBatch.entry320019029.tree,13,true,6,LeafCertificates.tail PortBatch.entry320019029.tree 13 true g2430 24 6
    (by exact @PortBatch.case320019029) (by exact @boundg2430) (by decide) {13,0,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113264v3 : LeafCertificates.Entry :=
  ⟨"c16-320113264",PortBatch.entry320113264.tree,3,true,6,LeafCertificates.tail PortBatch.entry320113264.tree 3 true g2437 24 6
    (by exact @PortBatch.case320113264) (by exact @boundg2437) (by decide) {3,2,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2442 : Universal (edge g2442) 11 :=
  LeafCertificates.relabel g2442 g2080 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg2080) (by decide)

theorem boundg2444 : Universal (edge g2444) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2444))).get ([a128] : List (PortOrder.Rule (edge g2444))).get 24 12 (by decide) (by decide) (by decide)

def g2446p1 : Rule (edge g2446) :=
  labelled_rule g2446 g3 g2447 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg2447) (by decide) (by decide)

theorem boundg2448 : Universal (edge g2448) 24 :=
  combine_pieces g2448 g2449 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2449) (by exact @boundg45) (by decide) (by decide)

noncomputable def site320113264v10 : LeafCertificates.Entry :=
  ⟨"c16-320113264",PortBatch.entry320113264.tree,10,true,9,LeafCertificates.tail PortBatch.entry320113264.tree 10 true g2450 26 9
    (by exact @PortBatch.case320113264) (by exact @boundg2450) (by decide) {10,9,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2453 : Universal (edge g2453) 28 :=
  LeafCertificates.relabel g2453 g2076 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 6, 7, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg2076) (by decide)

theorem boundg2459 : Universal (edge g2459) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2459))).get ([a130] : List (PortOrder.Rule (edge g2459))).get 24 12 (by decide) (by decide) (by decide)

theorem boundg2463 : Universal (edge g2463) 24 :=
  combine_pieces g2463 g2464 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2464) (by exact @boundg24) (by decide) (by decide)

theorem boundg2468 : Universal (edge g2468) 28 :=
  by_window ([g2468p1] : List (Rule (edge g2468))).get 28 0 14 (by decide) (by decide)

noncomputable def site320113268v10 : LeafCertificates.Entry :=
  ⟨"c16-320113268",PortBatch.entry320113268.tree,10,false,9,LeafCertificates.tail PortBatch.entry320113268.tree 10 false g2450 26 9
    (by exact @PortBatch.case320113268) (by exact @boundg2450) (by decide) {10,9,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2470p0 : Rule (edge g2470) :=
  labelled_rule g2470 g2472 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg2472) (by exact @boundg3) (by decide) (by decide)

def g2475p1 : Rule (edge g2475) :=
  labelled_rule g2475 g3 g2476 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg2476) (by decide) (by decide)

noncomputable def site320113304v3 : LeafCertificates.Entry :=
  ⟨"c16-320113304",PortBatch.entry320113304.tree,3,false,6,LeafCertificates.tail PortBatch.entry320113304.tree 3 false g2437 24 6
    (by exact @PortBatch.case320113304) (by exact @boundg2437) (by decide) {3,2,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113304v4 : LeafCertificates.Entry :=
  ⟨"c16-320113304",PortBatch.entry320113304.tree,4,true,12,LeafCertificates.tail PortBatch.entry320113304.tree 4 true g2481 28 12
    (by exact @PortBatch.case320113304) (by exact @boundg2481) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113304v5 : LeafCertificates.Entry :=
  ⟨"c16-320113304",PortBatch.entry320113304.tree,5,true,12,LeafCertificates.tail PortBatch.entry320113304.tree 5 true g2481 28 12
    (by exact @PortBatch.case320113304) (by exact @boundg2481) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2483 : Universal (edge g2483) 24 :=
  combine_pieces g2483 g2484 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2484) (by exact @boundg24) (by decide) (by decide)

theorem boundg2487 : Universal (edge g2487) 14 :=
  LeafCertificates.relabel g2487 g2258 ([9, 3, 2, 4, 5, 7, 6, 8, 0, 1, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @boundg2258) (by decide)

theorem boundg2488 : Universal (edge g2488) 24 :=
  combine_pieces g2488 g2489 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2489) (by exact @boundg45) (by decide) (by decide)

noncomputable def site320113304v10 : LeafCertificates.Entry :=
  ⟨"c16-320113304",PortBatch.entry320113304.tree,10,true,9,LeafCertificates.tail PortBatch.entry320113304.tree 10 true g2490 26 9
    (by exact @PortBatch.case320113304) (by exact @boundg2490) (by decide) {10,9,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2493 : Universal (edge g2493) 28 :=
  LeafCertificates.relabel g2493 g2048 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 6, 7, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg2048) (by decide)

noncomputable def site320113308v4 : LeafCertificates.Entry :=
  ⟨"c16-320113308",PortBatch.entry320113308.tree,4,true,12,LeafCertificates.tail PortBatch.entry320113308.tree 4 true g2499 28 12
    (by exact @PortBatch.case320113308) (by exact @boundg2499) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113308v5 : LeafCertificates.Entry :=
  ⟨"c16-320113308",PortBatch.entry320113308.tree,5,true,12,LeafCertificates.tail PortBatch.entry320113308.tree 5 true g2499 28 12
    (by exact @PortBatch.case320113308) (by exact @boundg2499) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113308v10 : LeafCertificates.Entry :=
  ⟨"c16-320113308",PortBatch.entry320113308.tree,10,false,9,LeafCertificates.tail PortBatch.entry320113308.tree 10 false g2490 26 9
    (by exact @PortBatch.case320113308) (by exact @boundg2490) (by decide) {10,9,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2507 : Universal (edge g2507) 14 :=
  LeafCertificates.relabel g2507 g2425 ([0, 7, 8, 9, 10, 11, 12, 13, 6, 5, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @boundg2425) (by decide)

theorem boundg2510 : Universal (edge g2510) 22 :=
  by_window ([g2510p1] : List (Rule (edge g2510))).get 22 0 11 (by decide) (by decide)

def g2514p1 : Rule (edge g2514) :=
  labelled_rule g2514 g2516 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg2516) (by exact @boundg3) (by decide) (by decide)

theorem boundg2518 : Universal (edge g2518) 16 :=
  combine_pieces g2518 g2519 g23 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2]).get
    16 4 (by exact @boundg2519) (by exact @boundg23) (by decide) (by decide)

def g2531p2 : Rule (edge g2531) :=
  labelled_rule g2531 g1075 g2532 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg1075) (by exact @boundg2532) (by decide) (by decide)

theorem boundg2533 : Universal (edge g2533) 6 :=
  LeafCertificates.relabel g2533 g1965 ([2, 1, 0, 5, 3, 4]).get false (by decide) (by decide) (by exact @boundg1965) (by decide)

def g2542p6 : Rule (edge g2542) :=
  labelled_rule g2542 g2522 g2543 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6)]).get
    4 8 (by exact @boundg2522) (by exact @boundg2543) (by decide) (by decide)

def g2542p4 : Rule (edge g2542) :=
  labelled_rule g2542 g3 g2545 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg3) (by exact @boundg2545) (by decide) (by decide)

def g2549p2 : Rule (edge g2549) :=
  labelled_rule g2549 g2522 g2532 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg2522) (by exact @boundg2532) (by decide) (by decide)

def g2551p2 : Rule (edge g2551) :=
  labelled_rule g2551 g26 g2532 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg26) (by exact @boundg2532) (by decide) (by decide)

def g2552p2 : Rule (edge g2552) :=
  labelled_rule g2552 g24 g2532 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3)]).get
    2 4 (by exact @boundg24) (by exact @boundg2532) (by decide) (by decide)

def g2555p2 : Rule (edge g2555) :=
  labelled_rule g2555 g2522 g2556 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 13 (by exact @boundg2522) (by exact @boundg2556) (by decide) (by decide)

theorem boundg2560 : Universal (edge g2560) 11 :=
  by_window ([g2560p2, g2560p6] : List (Rule (edge g2560))).get 11 0 5 (by decide) (by decide)

theorem boundg2562 : Universal (edge g2562) 16 :=
  combine_pieces g2562 g2519 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1]).get
    16 2 (by exact @boundg2519) (by exact @boundg45) (by decide) (by decide)

theorem boundg2566 : Universal (edge g2566) 24 :=
  LeafCertificates.relabel g2566 g2094 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get true (by decide) (by decide) (by exact @boundg2094) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
