import Sumner_LeafCertificates
import Sumner_PureSites03
import Sumner_PureSitesLayer01x01
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x03
import Sumner_PureSitesLayer01x04
import Sumner_PureSitesLayer01x05
import Sumner_PureSitesLayer01x06
import Sumner_PureSitesLayer01x07
import Sumner_PureSitesLayer01x08
import Sumner_PureSitesLayer01x10
import Sumner_PureSitesLayer01x11
import Sumner_PureSitesLayer01x12
import Sumner_PureSitesLayer01x13
import Sumner_PureSitesLayer01x14
import Sumner_PureSitesLayer01x15
import Sumner_PureSitesLayer01x16
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer02x05

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg1768 : Universal (edge g1768) 13 :=
  LeafCertificates.relabel g1768 g1283 ([0, 1, 2, 3, 4, 7, 6, 5, 9, 8]).get true (by decide) (by decide) (by exact @boundg1283) (by decide)

theorem boundg1769 : Universal (edge g1769) 18 :=
  combine_pieces g1769 g1402 g1770 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @boundg1402) (by exact @boundg1770) (by decide) (by decide)

theorem boundg1779 : Universal (edge g1779) 6 :=
  LeafCertificates.relabel g1779 g1473 ([3, 2, 5, 4, 1, 0]).get false (by decide) (by decide) (by exact @boundg1473) (by decide)

def g1783p4 : Rule (edge g1783) :=
  labelled_rule g1783 g3 g1784 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg1784) (by decide) (by decide)

theorem boundg1786 : Universal (edge g1786) 9 :=
  combine_pieces g1786 g1402 g193 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 4 (by exact @boundg1402) (by exact @boundg193) (by decide) (by decide)

noncomputable def a56 : PortOrder.Rule (edge g1797) :=
  PortOrder.labelled g1797 (PortOrder.four 4 0 9 0) (PortOrder.four 4 0 11 0) (PortOrder.four 13 0 11 0)
    (PortOrder.forests g193 g3 g1720 g3) (PortOrder.four_bounds g193 g3 g1720 g3 (by exact @boundg193) (by exact @boundg3) (by exact @boundg1720) (by exact @boundg3))
    a56roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1797.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g193 g3 g1720 g3) p)) (a56roles e.1) (a56roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a57 : PortOrder.Rule (edge g1797) :=
  PortOrder.labelled g1797 (PortOrder.four 0 3 10 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g3 g92 g1798 g3) (PortOrder.four_bounds g3 g92 g1798 g3 (by exact @boundg3) (by exact @boundg92) (by exact @boundg1798) (by exact @boundg3))
    a57roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1797.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g92 g1798 g3) p)) (a57roles e.1) (a57roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g1819p0 : Rule (edge g1819) :=
  labelled_rule g1819 g1820 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg1820) (by exact @boundg3) (by decide) (by decide)

theorem boundg1828 : Universal (edge g1828) 11 :=
  LeafCertificates.relabel g1828 g1720 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg1720) (by decide)

theorem boundg1838 : Universal (edge g1838) 8 :=
  LeafCertificates.relabel g1838 g414 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg414) (by decide)

theorem boundg1860 : Universal (edge g1860) 10 :=
  by_window ([g1860p3, g1860p2] : List (Rule (edge g1860))).get 10 2 3 (by decide) (by decide)

theorem boundg1895 : Universal (edge g1895) 8 :=
  LeafCertificates.relabel g1895 g1402 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg1402) (by decide)

noncomputable def site215010824v0 : LeafCertificates.Entry :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,0,false,0,LeafCertificates.tail PortBatch.entry215010824.tree 0 false g1896 17 0
    (by exact @PortBatch.case215010824) (by exact @boundg1896) (by decide) {0,1,10,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215010824v1 : LeafCertificates.Entry :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,1,true,0,LeafCertificates.tail PortBatch.entry215010824.tree 1 true g1897 16 0
    (by exact @PortBatch.case215010824) (by exact @boundg1897) (by decide) {1,0,2,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1907 : Universal (edge g1907) 12 :=
  combine_pieces g1907 g1908 g23 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 4 (by exact @boundg1908) (by exact @boundg23) (by decide) (by decide)

noncomputable def a64 : PortOrder.Rule (edge g1906) :=
  PortOrder.labelled g1906 (PortOrder.four 2 0 11 0) (PortOrder.four 2 0 13 0) (PortOrder.four 13 0 13 0)
    (PortOrder.forests g38 g3 g1909 g3) (PortOrder.four_bounds g38 g3 g1909 g3 (by exact @boundg38) (by exact @boundg3) (by exact @boundg1909) (by exact @boundg3))
    a64roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1906.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g38 g3 g1909 g3) p)) (a64roles e.1) (a64roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1913 : Universal (edge g1913) 12 :=
  LeafCertificates.relabel g1913 g1908 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg1908) (by decide)

theorem boundg1914 : Universal (edge g1914) 8 :=
  LeafCertificates.relabel g1914 g1152 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg1152) (by decide)

theorem boundg1918 : Universal (edge g1918) 8 :=
  LeafCertificates.relabel g1918 g877 ([2, 1, 3, 4, 5, 0, 6]).get false (by decide) (by decide) (by exact @boundg877) (by decide)

def g1920p1 : Rule (edge g1920) :=
  labelled_rule g1920 g3 g1921 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg1921) (by decide) (by decide)

def g1920p2 : Rule (edge g1920) :=
  labelled_rule g1920 g1922 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg1922) (by exact @boundg3) (by decide) (by decide)

theorem boundg1926 : Universal (edge g1926) 8 :=
  LeafCertificates.relabel g1926 g1270 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg1270) (by decide)

noncomputable def a65 : PortOrder.Rule (edge g1929) :=
  PortOrder.labelled g1929 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 9 0) (PortOrder.four 0 10 9 0)
    (PortOrder.forests g3 g24 g1930 g3) (PortOrder.four_bounds g3 g24 g1930 g3 (by exact @boundg3) (by exact @boundg24) (by exact @boundg1930) (by exact @boundg3))
    a65roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1929.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g24 g1930 g3) p)) (a65roles e.1) (a65roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1931 : Universal (edge g1931) 9 :=
  LeafCertificates.relabel g1931 g1930 ([6, 0, 1, 2, 3, 4, 5, 7]).get false (by decide) (by decide) (by exact @boundg1930) (by decide)

theorem boundg1933 : Universal (edge g1933) 15 :=
  combine_pieces g1933 g1934 g1930 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 9 (by exact @boundg1934) (by exact @boundg1930) (by decide) (by decide)

theorem boundg1937 : Universal (edge g1937) 6 :=
  LeafCertificates.relabel g1937 g1255 ([1, 2, 3, 4, 0]).get true (by decide) (by decide) (by exact @boundg1255) (by decide)

theorem boundg1939 : Universal (edge g1939) 15 :=
  combine_pieces g1939 g1268 g1930 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 9 (by exact @boundg1268) (by exact @boundg1930) (by decide) (by decide)

def g1938p0 : Rule (edge g1938) :=
  labelled_rule g1938 g3 g1940 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg3) (by exact @boundg1940) (by decide) (by decide)

noncomputable def site215011848v1 : LeafCertificates.Entry :=
  ⟨"c16-215011848",PortBatch.entry215011848.tree,1,true,0,LeafCertificates.tail PortBatch.entry215011848.tree 1 true g1941 16 0
    (by exact @PortBatch.case215011848) (by exact @boundg1941) (by decide) {1,0,2,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215011848v2 : LeafCertificates.Entry :=
  ⟨"c16-215011848",PortBatch.entry215011848.tree,2,false,1,LeafCertificates.tail PortBatch.entry215011848.tree 2 false g1942 18 1
    (by exact @PortBatch.case215011848) (by exact @boundg1942) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1945 : Universal (edge g1945) 10 :=
  combine_pieces g1945 g1270 g1741 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 5 (by exact @boundg1270) (by exact @boundg1741) (by decide) (by decide)

def g1944p2 : Rule (edge g1944) :=
  labelled_rule g1944 g3 g1946 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 18 (by exact @boundg3) (by exact @boundg1946) (by decide) (by decide)

noncomputable def a67 : PortOrder.Rule (edge g1947) :=
  PortOrder.labelled g1947 (PortOrder.four 1 5 7 0) (PortOrder.four 1 8 8 0) (PortOrder.four 13 8 13 0)
    (PortOrder.forests g13 g1270 g1948 g3) (PortOrder.four_bounds g13 g1270 g1948 g3 (by exact @boundg13) (by exact @boundg1270) (by exact @boundg1948) (by exact @boundg3))
    a67roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1947.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g13 g1270 g1948 g3) p)) (a67roles e.1) (a67roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1949 : Universal (edge g1949) 11 :=
  combine_pieces g1949 g464 g23 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 4 (by exact @boundg464) (by exact @boundg23) (by decide) (by decide)

theorem boundg1952 : Universal (edge g1952) 15 :=
  combine_pieces g1952 g464 g1152 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @boundg464) (by exact @boundg1152) (by decide) (by decide)

theorem boundg1953 : Universal (edge g1953) 15 :=
  combine_pieces g1953 g1954 g593 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @boundg1954) (by exact @boundg593) (by decide) (by decide)

def g1959p0 : Rule (edge g1959) :=
  labelled_rule g1959 g13 g1960 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg13) (by exact @boundg1960) (by decide) (by decide)

theorem boundg1961 : Universal (edge g1961) 9 :=
  combine_pieces g1961 g253 g496 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4]).get
    6 5 (by exact @boundg253) (by exact @boundg496) (by decide) (by decide)

def g1959p3 : Rule (edge g1959) :=
  labelled_rule g1959 g3 g1954 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 14 (by exact @boundg3) (by exact @boundg1954) (by decide) (by decide)

def g1965p2 : Rule (edge g1965) :=
  labelled_rule g1965 g38 g477 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2)]).get
    2 3 (by exact @boundg38) (by exact @boundg477) (by decide) (by decide)

def g1973p3 : Rule (edge g1973) :=
  labelled_rule g1973 g3 g1974 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg1974) (by decide) (by decide)

def g1981p2 : Rule (edge g1981) :=
  labelled_rule g1981 g3 g1982 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg3) (by exact @boundg1982) (by decide) (by decide)

theorem boundg1983 : Universal (edge g1983) 19 :=
  combine_pieces g1983 g1908 g96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    12 12 (by exact @boundg1908) (by exact @boundg96) (by decide) (by decide)

theorem boundg1986 : Universal (edge g1986) 20 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1986))).get ([a70] : List (PortOrder.Rule (edge g1986))).get 20 10 (by decide) (by decide) (by decide)

noncomputable def a71 : PortOrder.Rule (edge g1988) :=
  PortOrder.labelled g1988 (PortOrder.four 0 8 2 0) (PortOrder.four 0 10 2 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g3 g1989 g24 g3) (PortOrder.four_bounds g3 g1989 g24 g3 (by exact @boundg3) (by exact @boundg1989) (by exact @boundg24) (by exact @boundg3))
    a71roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1988.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1989 g24 g3) p)) (a71roles e.1) (a71roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site215330812v8 : LeafCertificates.Entry :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,8,false,0,LeafCertificates.tail PortBatch.entry215330812.tree 8 false g1994 16 0
    (by exact @PortBatch.case215330812) (by exact @boundg1994) (by decide) {8,0,9,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1998 : Universal (edge g1998) 10 :=
  LeafCertificates.relabel g1998 g1704 ([0, 1, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg1704) (by decide)

theorem boundg1999 : Universal (edge g1999) 14 :=
  combine_pieces g1999 g2000 g253 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 6 (by exact @boundg2000) (by exact @boundg253) (by decide) (by decide)

theorem boundg2002 : Universal (edge g2002) 15 :=
  combine_pieces g2002 g2003 g133 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 7 (by exact @boundg2003) (by exact @boundg133) (by decide) (by decide)

theorem boundg2013 : Universal (edge g2013) 14 :=
  combine_pieces g2013 g2003 g141 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 6 (by exact @boundg2003) (by exact @boundg141) (by decide) (by decide)

theorem boundg2014 : Universal (edge g2014) 20 :=
  combine_pieces g2014 g143 g1908 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 12 (by exact @boundg143) (by exact @boundg1908) (by decide) (by decide)

theorem boundg2017 : Universal (edge g2017) 20 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2017))).get ([a75] : List (PortOrder.Rule (edge g2017))).get 20 10 (by decide) (by decide) (by decide)

theorem boundg2020 : Universal (edge g2020) 10 :=
  LeafCertificates.relabel g2020 g1259 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg1259) (by decide)

noncomputable def site215330815v8 : LeafCertificates.Entry :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,8,false,0,LeafCertificates.tail PortBatch.entry215330815.tree 8 false g2023 16 0
    (by exact @PortBatch.case215330815) (by exact @boundg2023) (by decide) {8,0,9,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2026 : Universal (edge g2026) 13 :=
  LeafCertificates.relabel g2026 g1909 ([0, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg1909) (by decide)

theorem boundg2029 : Universal (edge g2029) 15 :=
  combine_pieces g2029 g2003 g164 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 7 (by exact @boundg2003) (by exact @boundg164) (by decide) (by decide)

theorem boundg2031 : Universal (edge g2031) 18 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2031))).get ([a78] : List (PortOrder.Rule (edge g2031))).get 18 9 (by decide) (by decide) (by decide)

theorem boundg2037 : Universal (edge g2037) 7 :=
  LeafCertificates.relabel g2037 g1784 ([1, 2, 3, 0, 5, 4, 6]).get false (by decide) (by decide) (by exact @boundg1784) (by decide)

theorem boundg2039 : Universal (edge g2039) 14 :=
  combine_pieces g2039 g2003 g176 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 6 (by exact @boundg2003) (by exact @boundg176) (by decide) (by decide)

theorem boundg2040 : Universal (edge g2040) 16 :=
  LeafCertificates.relabel g2040 g2023 ([2, 3, 4, 5, 6, 1, 0, 7, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg2023) (by decide)

noncomputable def site224619413v1 : LeafCertificates.Entry :=
  ⟨"c16-224619413",PortBatch.entry224619413.tree,1,false,0,LeafCertificates.tail PortBatch.entry224619413.tree 1 false g2041 16 0
    (by exact @PortBatch.case224619413) (by exact @boundg2041) (by decide) {1,0,2,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2054 : Universal (edge g2054) 8 :=
  LeafCertificates.relabel g2054 g1948 ([0, 5, 4, 6, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg1948) (by decide)

theorem boundg2057 : Universal (edge g2057) 8 :=
  LeafCertificates.relabel g2057 g1213 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @boundg1213) (by decide)

theorem boundg2060 : Universal (edge g2060) 12 :=
  combine_pieces g2060 g2061 g92 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 4 (by exact @boundg2061) (by exact @boundg92) (by decide) (by decide)

theorem boundg2064 : Universal (edge g2064) 9 :=
  LeafCertificates.relabel g2064 g1753 ([0, 6, 5, 7, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg1753) (by decide)

theorem boundg2067 : Universal (edge g2067) 16 :=
  LeafCertificates.relabel g2067 g1994 ([2, 3, 4, 5, 6, 1, 0, 7, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg1994) (by decide)

noncomputable def site224619416v1 : LeafCertificates.Entry :=
  ⟨"c16-224619416",PortBatch.entry224619416.tree,1,false,0,LeafCertificates.tail PortBatch.entry224619416.tree 1 false g2068 16 0
    (by exact @PortBatch.case224619416) (by exact @boundg2068) (by decide) {1,0,2,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2071 : Universal (edge g2071) 12 :=
  combine_pieces g2071 g2072 g92 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @boundg2072) (by exact @boundg92) (by decide) (by decide)

noncomputable def site224681309v0 : LeafCertificates.Entry :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,0,true,0,LeafCertificates.tail PortBatch.entry224681309.tree 0 true g2086 16 0
    (by exact @PortBatch.case224681309) (by exact @boundg2086) (by decide) {0,1,9,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681309v1 : LeafCertificates.Entry :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,1,false,0,LeafCertificates.tail PortBatch.entry224681309.tree 1 false g2087 16 0
    (by exact @PortBatch.case224681309) (by exact @boundg2087) (by decide) {1,0,2,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2090 : Universal (edge g2090) 10 :=
  LeafCertificates.relabel g2090 g1989 ([4, 5, 6, 7, 1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg1989) (by decide)

theorem boundg2105 : Universal (edge g2105) 10 :=
  LeafCertificates.relabel g2105 g1268 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg1268) (by decide)

def g2109p1 : Rule (edge g2109) :=
  labelled_rule g2109 g3 g2110 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg2110) (by decide) (by decide)

noncomputable def site224681313v1 : LeafCertificates.Entry :=
  ⟨"c16-224681313",PortBatch.entry224681313.tree,1,false,0,LeafCertificates.tail PortBatch.entry224681313.tree 1 false g2112 16 0
    (by exact @PortBatch.case224681313) (by exact @boundg2112) (by decide) {1,0,2,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def a94 : PortOrder.Rule (edge g2114) :=
  PortOrder.labelled g2114 (PortOrder.four 0 3 7 0) (PortOrder.four 0 3 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests g3 g26 g1948 g3) (PortOrder.four_bounds g3 g26 g1948 g3 (by exact @boundg3) (by exact @boundg26) (by exact @boundg1948) (by exact @boundg3))
    a94roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2114.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g26 g1948 g3) p)) (a94roles e.1) (a94roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2118 : Universal (edge g2118) 7 :=
  LeafCertificates.relabel g2118 g1216 ([0, 4, 5, 1, 2, 3]).get false (by decide) (by decide) (by exact @boundg1216) (by decide)

noncomputable def a96 : PortOrder.Rule (edge g2120) :=
  PortOrder.labelled g2120 (PortOrder.four 0 3 8 0) (PortOrder.four 0 3 9 0) (PortOrder.four 0 11 9 0)
    (PortOrder.forests g3 g26 g1930 g3) (PortOrder.four_bounds g3 g26 g1930 g3 (by exact @boundg3) (by exact @boundg26) (by exact @boundg1930) (by exact @boundg3))
    a96roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2120.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g26 g1930 g3) p)) (a96roles e.1) (a96roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2127 : Universal (edge g2127) 11 :=
  LeafCertificates.relabel g2127 g464 ([1, 0, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg464) (by decide)

theorem boundg2133 : Universal (edge g2133) 19 :=
  combine_pieces g2133 g2134 g1268 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 10 (by exact @boundg2134) (by exact @boundg1268) (by decide) (by decide)

theorem boundg2135 : Universal (edge g2135) 18 :=
  combine_pieces g2135 g2136 g1270 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 8 (by exact @boundg2136) (by exact @boundg1270) (by decide) (by decide)

noncomputable def site303733016v4 : LeafCertificates.Entry :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,4,false,3,LeafCertificates.tail PortBatch.entry303733016.tree 4 false g2139 22 3
    (by exact @PortBatch.case303733016) (by exact @boundg2139) (by decide) {4,3,5,6,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2142 : Universal (edge g2142) 12 :=
  LeafCertificates.relabel g2142 g2061 ([3, 2, 1, 0, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg2061) (by decide)

noncomputable def site303733016v8 : LeafCertificates.Entry :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,8,true,0,LeafCertificates.tail PortBatch.entry303733016.tree 8 true g2143 16 0
    (by exact @PortBatch.case303733016) (by exact @boundg2143) (by decide) {8,0,9,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2151 : Universal (edge g2151) 14 :=
  LeafCertificates.relabel g2151 g2000 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2000) (by decide)

theorem boundg2156 : Universal (edge g2156) 14 :=
  LeafCertificates.relabel g2156 g2098 ([3, 2, 1, 0, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg2098) (by decide)

theorem boundg2158 : Universal (edge g2158) 17 :=
  combine_pieces g2158 g2159 g1270 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 8 (by exact @boundg2159) (by exact @boundg1270) (by decide) (by decide)

theorem boundg2167 : Universal (edge g2167) 19 :=
  combine_pieces g2167 g117 g2072 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    12 12 (by exact @boundg117) (by exact @boundg2072) (by decide) (by decide)

theorem boundg2168 : Universal (edge g2168) 19 :=
  combine_pieces g2168 g2169 g1268 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 10 (by exact @boundg2169) (by exact @boundg1268) (by decide) (by decide)

theorem boundg2170 : Universal (edge g2170) 18 :=
  combine_pieces g2170 g2171 g1270 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 8 (by exact @boundg2171) (by exact @boundg1270) (by decide) (by decide)

noncomputable def site303733019v4 : LeafCertificates.Entry :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,4,false,3,LeafCertificates.tail PortBatch.entry303733019.tree 4 false g2174 22 3
    (by exact @PortBatch.case303733019) (by exact @boundg2174) (by decide) {4,3,5,6,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2182 : Universal (edge g2182) 17 :=
  combine_pieces g2182 g2183 g1270 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 8 (by exact @boundg2183) (by exact @boundg1270) (by decide) (by decide)

theorem boundg2195 : Universal (edge g2195) 8 :=
  combine_pieces g2195 g1270 g26 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 3 (by exact @boundg1270) (by exact @boundg26) (by decide) (by decide)

noncomputable def a101 : PortOrder.Rule (edge g2199) :=
  PortOrder.labelled g2199 (PortOrder.four 0 4 6 0) (PortOrder.four 0 4 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g3 g14 g1268 g3) (PortOrder.four_bounds g3 g14 g1268 g3 (by exact @boundg3) (by exact @boundg14) (by exact @boundg1268) (by exact @boundg3))
    a101roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2199.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g14 g1268 g3) p)) (a101roles e.1) (a101roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site313765118v4 : LeafCertificates.Entry :=
  ⟨"c16-313765118",PortBatch.entry313765118.tree,4,true,12,LeafCertificates.tail PortBatch.entry313765118.tree 4 true g2200 28 12
    (by exact @PortBatch.case313765118) (by exact @boundg2200) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site313765118v5 : LeafCertificates.Entry :=
  ⟨"c16-313765118",PortBatch.entry313765118.tree,5,true,12,LeafCertificates.tail PortBatch.entry313765118.tree 5 true g2200 28 12
    (by exact @PortBatch.case313765118) (by exact @boundg2200) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site313765118v6 : LeafCertificates.Entry :=
  ⟨"c16-313765118",PortBatch.entry313765118.tree,6,true,12,LeafCertificates.tail PortBatch.entry313765118.tree 6 true g2200 28 12
    (by exact @PortBatch.case313765118) (by exact @boundg2200) (by decide) {6,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def a104 : PortOrder.Rule (edge g2210) :=
  PortOrder.labelled g2210 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g3 g26 g2211 g3) (PortOrder.four_bounds g3 g26 g2211 g3 (by exact @boundg3) (by exact @boundg26) (by exact @boundg2211) (by exact @boundg3))
    a104roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2210.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g26 g2211 g3) p)) (a104roles e.1) (a104roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a105 : PortOrder.Rule (edge g2212) :=
  PortOrder.labelled g2212 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g3 g26 g2213 g3) (PortOrder.four_bounds g3 g26 g2213 g3 (by exact @boundg3) (by exact @boundg26) (by exact @boundg2213) (by exact @boundg3))
    a105roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2212.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g26 g2213 g3) p)) (a105roles e.1) (a105roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a107 : PortOrder.Rule (edge g2227) :=
  PortOrder.labelled g2227 (PortOrder.four 0 11 2 0) (PortOrder.four 0 13 2 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g3 g2228 g24 g3) (PortOrder.four_bounds g3 g2228 g24 g3 (by exact @boundg3) (by exact @boundg2228) (by exact @boundg24) (by exact @boundg3))
    a107roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2227.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2228 g24 g3) p)) (a107roles e.1) (a107roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2236 : Universal (edge g2236) 10 :=
  LeafCertificates.relabel g2236 g2219 ([2, 3, 1, 0, 4, 5]).get false (by decide) (by decide) (by exact @boundg2219) (by decide)

def g2240p2 : Rule (edge g2240) :=
  labelled_rule g2240 g3 g2241 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg2241) (by decide) (by decide)

theorem boundg2243 : Universal (edge g2243) 14 :=
  LeafCertificates.relabel g2243 g2003 ([2, 3, 4, 5, 6, 1, 0, 7]).get false (by decide) (by decide) (by exact @boundg2003) (by decide)

def g2254p2 : Rule (edge g2254) :=
  labelled_rule g2254 g2255 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg2255) (by exact @boundg3) (by decide) (by decide)

theorem boundg2256 : Universal (edge g2256) 15 :=
  combine_pieces g2256 g117 g1270 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 8 (by exact @boundg117) (by exact @boundg1270) (by decide) (by decide)

def g2260p2 : Rule (edge g2260) :=
  labelled_rule g2260 g2261 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg2261) (by exact @boundg3) (by decide) (by decide)

noncomputable def a110 : PortOrder.Rule (edge g2266) :=
  PortOrder.labelled g2266 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g3 g26 g2267 g3) (PortOrder.four_bounds g3 g26 g2267 g3 (by exact @boundg3) (by exact @boundg26) (by exact @boundg2267) (by exact @boundg3))
    a110roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2266.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g26 g2267 g3) p)) (a110roles e.1) (a110roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site314128340v2 : LeafCertificates.Entry :=
  ⟨"c16-314128340",PortBatch.entry314128340.tree,2,false,0,LeafCertificates.tail PortBatch.entry314128340.tree 2 false g2272 16 0
    (by exact @PortBatch.case314128340) (by exact @boundg2272) (by decide) {2,1,3,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2273 : Universal (edge g2273) 22 :=
  combine_pieces g2273 g2274 g26 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg2274) (by exact @boundg26) (by decide) (by decide)

def g2275p2 : Rule (edge g2275) :=
  labelled_rule g2275 g3 g2276 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg2276) (by decide) (by decide)

def g2280p2 : Rule (edge g2280) :=
  labelled_rule g2280 g3 g2283 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg3) (by exact @boundg2283) (by decide) (by decide)

def g2284p2 : Rule (edge g2284) :=
  labelled_rule g2284 g3 g2285 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg2285) (by decide) (by decide)

def g2302p7 : Rule (edge g2302) :=
  labelled_rule g2302 g2304 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg2304) (by exact @boundg3) (by decide) (by decide)

noncomputable def site314892748v1 : LeafCertificates.Entry :=
  ⟨"c16-314892748",PortBatch.entry314892748.tree,1,true,0,LeafCertificates.tail PortBatch.entry314892748.tree 1 true g2314 16 0
    (by exact @PortBatch.case314892748) (by exact @boundg2314) (by decide) {1,0,2,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314892748v2 : LeafCertificates.Entry :=
  ⟨"c16-314892748",PortBatch.entry314892748.tree,2,false,1,LeafCertificates.tail PortBatch.entry314892748.tree 2 false g2315 18 1
    (by exact @PortBatch.case314892748) (by exact @boundg2315) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2318 : Universal (edge g2318) 10 :=
  combine_pieces g2318 g1270 g2319 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 5 (by exact @boundg1270) (by exact @boundg2319) (by decide) (by decide)

theorem boundg2320 : Universal (edge g2320) 11 :=
  combine_pieces g2320 g464 g102 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 4 (by exact @boundg464) (by exact @boundg102) (by decide) (by decide)

def g2317p2 : Rule (edge g2317) :=
  labelled_rule g2317 g3 g2321 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 18 (by exact @boundg3) (by exact @boundg2321) (by decide) (by decide)

theorem boundg2328 : Universal (edge g2328) 7 :=
  combine_pieces g2328 g2319 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg2319) (by exact @boundg24) (by decide) (by decide)

theorem boundg2330 : Universal (edge g2330) 18 :=
  combine_pieces g2330 g2321 g92 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 4 (by exact @boundg2321) (by exact @boundg92) (by decide) (by decide)

theorem boundg2340 : Universal (edge g2340) 6 :=
  LeafCertificates.relabel g2340 g1971 ([0, 2, 1, 3, 5, 4]).get true (by decide) (by decide) (by exact @boundg1971) (by decide)

theorem boundg2341 : Universal (edge g2341) 13 :=
  combine_pieces g2341 g760 g593 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 6 (by exact @boundg760) (by exact @boundg593) (by decide) (by decide)

theorem boundg2345 : Universal (edge g2345) 9 :=
  LeafCertificates.relabel g2345 g1209 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @boundg1209) (by decide)

theorem boundg2346 : Universal (edge g2346) 15 :=
  combine_pieces g2346 g2347 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3]).get
    15 6 (by exact @boundg2347) (by exact @boundg11) (by decide) (by decide)

theorem boundg2358 : Universal (edge g2358) 5 :=
  LeafCertificates.relabel g2358 g2319 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg2319) (by decide)

theorem boundg2361 : Universal (edge g2361) 5 :=
  LeafCertificates.relabel g2361 g942 ([4, 2, 1, 3, 0]).get true (by decide) (by decide) (by exact @boundg942) (by decide)

def g2363p1 : Rule (edge g2363) :=
  labelled_rule g2363 g2364 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg2364) (by exact @boundg3) (by decide) (by decide)

theorem boundg2367 : Universal (edge g2367) 20 :=
  LeafCertificates.relabel g2367 g1714 ([1, 0, 6, 7, 8, 9, 10, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg1714) (by decide)

noncomputable def site320019001v0 : LeafCertificates.Entry :=
  ⟨"c16-320019001",PortBatch.entry320019001.tree,0,false,0,LeafCertificates.tail PortBatch.entry320019001.tree 0 false g2384 16 0
    (by exact @PortBatch.case320019001) (by exact @boundg2384) (by decide) {0,1,9,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2385 : Universal (edge g2385) 16 :=
  LeafCertificates.relabel g2385 g2384 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2384) (by decide)

theorem boundg2401 : Universal (edge g2401) 16 :=
  LeafCertificates.relabel g2401 g2068 ([0, 8, 9, 10, 11, 12, 13, 14, 2, 1, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg2068) (by decide)

noncomputable def site320019029v0 : LeafCertificates.Entry :=
  ⟨"c16-320019029",PortBatch.entry320019029.tree,0,false,0,LeafCertificates.tail PortBatch.entry320019029.tree 0 false g2417 16 0
    (by exact @PortBatch.case320019029) (by exact @boundg2417) (by decide) {0,1,9,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2418 : Universal (edge g2418) 16 :=
  LeafCertificates.relabel g2418 g2041 ([0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg2041) (by decide)

theorem boundg2434 : Universal (edge g2434) 14 :=
  combine_pieces g2434 g2072 g176 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    12 6 (by exact @boundg2072) (by exact @boundg176) (by decide) (by decide)

noncomputable def site320113264v0 : LeafCertificates.Entry :=
  ⟨"c16-320113264",PortBatch.entry320113264.tree,0,true,0,LeafCertificates.tail PortBatch.entry320113264.tree 0 true g2435 16 0
    (by exact @PortBatch.case320113264) (by exact @boundg2435) (by decide) {0,1,9,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2436 : Universal (edge g2436) 16 :=
  LeafCertificates.relabel g2436 g2087 ([0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg2087) (by decide)

theorem boundg2454 : Universal (edge g2454) 22 :=
  LeafCertificates.relabel g2454 g2174 ([0, 7, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg2174) (by decide)

theorem boundg2457 : Universal (edge g2457) 16 :=
  LeafCertificates.relabel g2457 g2112 ([0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg2112) (by decide)

def g2466p3 : Rule (edge g2466) :=
  labelled_rule g2466 g2467 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg2467) (by exact @boundg3) (by decide) (by decide)

def g2466p2 : Rule (edge g2466) :=
  labelled_rule g2466 g1741 g92 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4]).get
    5 4 (by exact @boundg1741) (by exact @boundg92) (by decide) (by decide)

noncomputable def site320113304v1 : LeafCertificates.Entry :=
  ⟨"c16-320113304",PortBatch.entry320113304.tree,1,false,0,LeafCertificates.tail PortBatch.entry320113304.tree 1 false g2479 16 0
    (by exact @PortBatch.case320113304) (by exact @boundg2479) (by decide) {1,0,2,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2494 : Universal (edge g2494) 22 :=
  LeafCertificates.relabel g2494 g2139 ([0, 7, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg2139) (by decide)

noncomputable def site320113308v1 : LeafCertificates.Entry :=
  ⟨"c16-320113308",PortBatch.entry320113308.tree,1,false,0,LeafCertificates.tail PortBatch.entry320113308.tree 1 false g2497 16 0
    (by exact @PortBatch.case320113308) (by exact @boundg2497) (by decide) {1,0,2,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2500 : Universal (edge g2500) 15 :=
  combine_pieces g2500 g2117 g164 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 7 (by exact @boundg2117) (by exact @boundg164) (by decide) (by decide)

noncomputable def a136 : PortOrder.Rule (edge g2502) :=
  PortOrder.labelled g2502 (PortOrder.four 0 3 8 0) (PortOrder.four 0 3 9 0) (PortOrder.four 0 11 9 0)
    (PortOrder.forests g3 g26 g1753 g3) (PortOrder.four_bounds g3 g26 g1753 g3 (by exact @boundg3) (by exact @boundg26) (by exact @boundg1753) (by exact @boundg3))
    a136roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2502.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g26 g1753 g3) p)) (a136roles e.1) (a136roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2504 : Universal (edge g2504) 14 :=
  combine_pieces g2504 g2117 g176 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 6 (by exact @boundg2117) (by exact @boundg176) (by decide) (by decide)

noncomputable def site324186650v1 : LeafCertificates.Entry :=
  ⟨"c16-324186650",PortBatch.entry324186650.tree,1,true,0,LeafCertificates.tail PortBatch.entry324186650.tree 1 true g2513 17 0
    (by exact @PortBatch.case324186650) (by exact @boundg2513) (by decide) {1,0,2,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2519p2 : Rule (edge g2519) :=
  labelled_rule g2519 g26 g2520 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 9 (by exact @boundg26) (by exact @boundg2520) (by decide) (by decide)

theorem boundg2522 : Universal (edge g2522) 4 :=
  LeafCertificates.relabel g2522 g779 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg779) (by decide)

def g2521p2 : Rule (edge g2521) :=
  labelled_rule g2521 g24 g2520 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 9 (by exact @boundg24) (by exact @boundg2520) (by decide) (by decide)

def g2514p0 : Rule (edge g2514) :=
  labelled_rule g2514 g193 g2524 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 14 (by exact @boundg193) (by exact @boundg2524) (by decide) (by decide)

theorem boundg2526 : Universal (edge g2526) 15 :=
  combine_pieces g2526 g2527 g23 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2]).get
    14 4 (by exact @boundg2527) (by exact @boundg23) (by decide) (by decide)

theorem boundg2534 : Universal (edge g2534) 7 :=
  combine_pieces g2534 g2535 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    7 1 (by exact @boundg2535) (by exact @boundg13) (by decide) (by decide)

noncomputable def site324186650v12 : LeafCertificates.Entry :=
  ⟨"c16-324186650",PortBatch.entry324186650.tree,12,false,1,LeafCertificates.tail PortBatch.entry324186650.tree 12 false g2538 18 1
    (by exact @PortBatch.case324186650) (by exact @boundg2538) (by decide) {12,0,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2543p2 : Rule (edge g2543) :=
  labelled_rule g2543 g1075 g477 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2)]).get
    3 3 (by exact @boundg1075) (by exact @boundg477) (by decide) (by decide)

def g2542p0 : Rule (edge g2542) :=
  labelled_rule g2542 g13 g2544 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 13 (by exact @boundg13) (by exact @boundg2544) (by decide) (by decide)

def g2542p2 : Rule (edge g2542) :=
  labelled_rule g2542 g1075 g2541 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @boundg1075) (by exact @boundg2541) (by decide) (by decide)

def g2545p2 : Rule (edge g2545) :=
  labelled_rule g2545 g24 g2541 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 10 (by exact @boundg24) (by exact @boundg2541) (by decide) (by decide)

def g2545p0 : Rule (edge g2545) :=
  labelled_rule g2545 g13 g2546 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 12 (by exact @boundg13) (by exact @boundg2546) (by decide) (by decide)

def g2553p0 : Rule (edge g2553) :=
  labelled_rule g2553 g38 g2546 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 12 (by exact @boundg38) (by exact @boundg2546) (by decide) (by decide)

theorem boundg2558 : Universal (edge g2558) 9 :=
  combine_pieces g2558 g2520 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    9 2 (by exact @boundg2520) (by exact @boundg45) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
