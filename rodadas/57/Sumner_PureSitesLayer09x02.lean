import Sumner_LeafCertificates
import Sumner_PureSites03
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x06
import Sumner_PureSitesLayer01x11
import Sumner_PureSitesLayer01x12
import Sumner_PureSitesLayer01x13
import Sumner_PureSitesLayer01x14
import Sumner_PureSitesLayer01x15
import Sumner_PureSitesLayer01x16
import Sumner_PureSitesLayer01x17
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer02x05
import Sumner_PureSitesLayer03x04
import Sumner_PureSitesLayer03x05
import Sumner_PureSitesLayer04x04
import Sumner_PureSitesLayer05x02
import Sumner_PureSitesLayer07x03
import Sumner_PureSitesLayer08x01
import Sumner_PureSitesLayer08x02
import Sumner_PureSitesLayer08x03

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg1888 : Universal (edge g1888) 11 :=
  LeafCertificates.relabel g1888 g1840 ([6, 0, 1, 2, 3, 4, 5, 7]).get false (by decide) (by decide) (by exact @boundg1840) (by decide)

theorem boundg1891 : Universal (edge g1891) 9 :=
  LeafCertificates.relabel g1891 g1868 ([7, 0, 1, 2, 3, 4, 6, 5, 8]).get false (by decide) (by decide) (by exact @boundg1868) (by decide)

noncomputable def site215010824v2 : LeafCertificates.Entry :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,2,false,3,LeafCertificates.tail PortBatch.entry215010824.tree 2 false g1898 20 3
    (by exact @PortBatch.case215010824) (by exact @boundg1898) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215010824v3 : LeafCertificates.Entry :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,3,true,3,LeafCertificates.tail PortBatch.entry215010824.tree 3 true g1902 22 3
    (by exact @PortBatch.case215010824) (by exact @boundg1902) (by decide) {3,2,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215010824v8 : LeafCertificates.Entry :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,8,false,9,LeafCertificates.tail PortBatch.entry215010824.tree 8 false g1910 26 9
    (by exact @PortBatch.case215010824) (by exact @boundg1910) (by decide) {8,7,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1924 : Universal (edge g1924) 20 :=
  by_window ([g1924p1] : List (Rule (edge g1924))).get 20 10 0 (by decide) (by decide)

noncomputable def site215011848v9 : LeafCertificates.Entry :=
  ⟨"c16-215011848",PortBatch.entry215011848.tree,9,true,11,LeafCertificates.tail PortBatch.entry215011848.tree 9 true g1955 27 11
    (by exact @PortBatch.case215011848) (by exact @boundg1955) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1963p2 : Rule (edge g1963) :=
  labelled_rule g1963 g3 g1964 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg1964) (by decide) (by decide)

theorem boundg1969 : Universal (edge g1969) 21 :=
  ScoreSeed.by_scores ([g1969p1, g1969p2] : List (Rule (edge g1969))).get 21 10 12 (by decide) middle270

def g1975p2 : Rule (edge g1975) :=
  labelled_rule g1975 g3 g1977 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1977) (by decide) (by decide)

theorem boundg1990 : Universal (edge g1990) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1990))).get ([a72] : List (PortOrder.Rule (edge g1990))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg2005 : Universal (edge g2005) 17 :=
  PortOrder.by_crossing ([g2005p7] : List (Rule (edge g2005))).get ([a73] : List (PortOrder.Rule (edge g2005))).get 17 8 (by decide) (by decide) (by decide)

theorem boundg2008 : Universal (edge g2008) 24 :=
  combine_pieces g2008 g2009 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    24 2 (by exact @boundg2009) (by exact @boundg24) (by decide) (by decide)

theorem boundg2021 : Universal (edge g2021) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2021))).get ([a77] : List (PortOrder.Rule (edge g2021))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg2032 : Universal (edge g2032) 24 :=
  combine_pieces g2032 g2033 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    24 2 (by exact @boundg2033) (by exact @boundg24) (by decide) (by decide)

noncomputable def a79 : PortOrder.Rule (edge g2043) :=
  PortOrder.labelled g2043 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g3 g24 g2044 g3) (PortOrder.four_bounds g3 g24 g2044 g3 (by exact @boundg3) (by exact @boundg24) (by exact @boundg2044) (by exact @boundg3))
    a79roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2043.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g24 g2044 g3) p)) (a79roles e.1) (a79roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a87 : PortOrder.Rule (edge g2078) :=
  PortOrder.labelled g2078 (PortOrder.four 0 10 3 0) (PortOrder.four 0 11 3 0) (PortOrder.four 0 11 13 0)
    (PortOrder.forests g3 g2079 g26 g3) (PortOrder.four_bounds g3 g2079 g26 g3 (by exact @boundg3) (by exact @boundg2079) (by exact @boundg26) (by exact @boundg3))
    a87roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2078.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2079 g26 g3) p)) (a87roles e.1) (a87roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2081 : Universal (edge g2081) 24 :=
  combine_pieces g2081 g2082 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    24 2 (by exact @boundg2082) (by exact @boundg24) (by decide) (by decide)

noncomputable def a90 : PortOrder.Rule (edge g2091) :=
  PortOrder.labelled g2091 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g3 g45 g2092 g3) (PortOrder.four_bounds g3 g45 g2092 g3 (by exact @boundg3) (by exact @boundg45) (by exact @boundg2092) (by exact @boundg3))
    a90roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2091.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g45 g2092 g3) p)) (a90roles e.1) (a90roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site224681309v6 : LeafCertificates.Entry :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,6,true,6,LeafCertificates.tail PortBatch.entry224681309.tree 6 true g2093 24 6
    (by exact @PortBatch.case224681309) (by exact @boundg2093) (by decide) {6,1,7,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def a95 : PortOrder.Rule (edge g2115) :=
  PortOrder.labelled g2115 (PortOrder.four 2 0 11 0) (PortOrder.four 2 0 13 0) (PortOrder.four 13 0 13 0)
    (PortOrder.forests g38 g3 g2092 g3) (PortOrder.four_bounds g38 g3 g2092 g3 (by exact @boundg38) (by exact @boundg3) (by exact @boundg2092) (by exact @boundg3))
    a95roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2115.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g38 g3 g2092 g3) p)) (a95roles e.1) (a95roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site224681313v11 : LeafCertificates.Entry :=
  ⟨"c16-224681313",PortBatch.entry224681313.tree,11,true,11,LeafCertificates.tail PortBatch.entry224681313.tree 11 true g2123 27 11
    (by exact @PortBatch.case224681313) (by exact @boundg2123) (by decide) {11,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2128 : Universal (edge g2128) 22 :=
  combine_pieces g2128 g2129 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    22 3 (by exact @boundg2129) (by exact @boundg26) (by decide) (by decide)

noncomputable def site303733016v9 : LeafCertificates.Entry :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,9,false,5,LeafCertificates.tail PortBatch.entry303733016.tree 9 false g2144 22 5
    (by exact @PortBatch.case303733016) (by exact @boundg2144) (by decide) {9,8,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2149 : Universal (edge g2149) 24 :=
  ScoreSeed.by_scores ([g2149p3, g2149p0] : List (Rule (edge g2149))).get 24 10 14 (by decide) middle279

theorem boundg2161 : Universal (edge g2161) 24 :=
  ScoreSeed.by_scores ([g2161p3, g2161p0] : List (Rule (edge g2161))).get 24 10 14 (by decide) middle281

noncomputable def site303733016v14 : LeafCertificates.Entry :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,14,true,12,LeafCertificates.tail PortBatch.entry303733016.tree 14 true g2165 28 12
    (by exact @PortBatch.case303733016) (by exact @boundg2165) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site303733016v15 : LeafCertificates.Entry :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,15,true,12,LeafCertificates.tail PortBatch.entry303733016.tree 15 true g2165 28 12
    (by exact @PortBatch.case303733016) (by exact @boundg2165) (by decide) {15,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site303733019v5 : LeafCertificates.Entry :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,5,true,12,LeafCertificates.tail PortBatch.entry303733019.tree 5 true g2175 28 12
    (by exact @PortBatch.case303733019) (by exact @boundg2175) (by decide) {5,4}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site303733019v6 : LeafCertificates.Entry :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,6,true,12,LeafCertificates.tail PortBatch.entry303733019.tree 6 true g2175 28 12
    (by exact @PortBatch.case303733019) (by exact @boundg2175) (by decide) {6,4}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site303733019v7 : LeafCertificates.Entry :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,7,true,12,LeafCertificates.tail PortBatch.entry303733019.tree 7 true g2175 28 12
    (by exact @PortBatch.case303733019) (by exact @boundg2175) (by decide) {7,4}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2185 : Universal (edge g2185) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2185))).get ([a99] : List (PortOrder.Rule (edge g2185))).get 24 12 (by decide) (by decide) (by decide)

noncomputable def site303733019v14 : LeafCertificates.Entry :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,14,true,12,LeafCertificates.tail PortBatch.entry303733019.tree 14 true g2187 28 12
    (by exact @PortBatch.case303733019) (by exact @boundg2187) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site303733019v15 : LeafCertificates.Entry :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,15,true,12,LeafCertificates.tail PortBatch.entry303733019.tree 15 true g2187 28 12
    (by exact @PortBatch.case303733019) (by exact @boundg2187) (by decide) {15,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2203 : Universal (edge g2203) 20 :=
  by_window ([g2203p2] : List (Rule (edge g2203))).get 20 10 0 (by decide) (by decide)

noncomputable def site313775104v0 : LeafCertificates.Entry :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,0,false,1,LeafCertificates.tail PortBatch.entry313775104.tree 0 false g2214 18 1
    (by exact @PortBatch.case313775104) (by exact @boundg2214) (by decide) {0,1,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site313775104v7 : LeafCertificates.Entry :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,7,true,3,LeafCertificates.tail PortBatch.entry313775104.tree 7 true g2229 22 3
    (by exact @PortBatch.case313775104) (by exact @boundg2229) (by decide) {7,2,8,9,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site313775104v12 : LeafCertificates.Entry :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,12,false,9,LeafCertificates.tail PortBatch.entry313775104.tree 12 false g2233 26 9
    (by exact @PortBatch.case313775104) (by exact @boundg2233) (by decide) {12,11,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2237 : Universal (edge g2237) 26 :=
  LeafCertificates.relabel g2237 g2233 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 12]).get false (by decide) (by decide) (by exact @boundg2233) (by decide)

theorem boundg2245 : Universal (edge g2245) 22 :=
  combine_pieces g2245 g2246 g26 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg2246) (by exact @boundg26) (by decide) (by decide)

def g2250p2 : Rule (edge g2250) :=
  labelled_rule g2250 g2251 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg2251) (by exact @boundg3) (by decide) (by decide)

theorem boundg2257 : Universal (edge g2257) 28 :=
  by_window ([g2257p2] : List (Rule (edge g2257))).get 28 14 0 (by decide) (by decide)

noncomputable def site314065084v11 : LeafCertificates.Entry :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,11,true,3,LeafCertificates.tail PortBatch.entry314065084.tree 11 true g2262 20 3
    (by exact @PortBatch.case314065084) (by exact @boundg2262) (by decide) {11,10,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314128340v7 : LeafCertificates.Entry :=
  ⟨"c16-314128340",PortBatch.entry314128340.tree,7,true,6,LeafCertificates.tail PortBatch.entry314128340.tree 7 true g2279 24 6
    (by exact @PortBatch.case314128340) (by exact @boundg2279) (by decide) {7,2,8,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314128340v15 : LeafCertificates.Entry :=
  ⟨"c16-314128340",PortBatch.entry314128340.tree,15,false,12,LeafCertificates.tail PortBatch.entry314128340.tree 15 false g2289 28 12
    (by exact @PortBatch.case314128340) (by exact @boundg2289) (by decide) {15,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314131412v3 : LeafCertificates.Entry :=
  ⟨"c16-314131412",PortBatch.entry314131412.tree,3,true,3,LeafCertificates.tail PortBatch.entry314131412.tree 3 true g2295 22 3
    (by exact @PortBatch.case314131412) (by exact @boundg2295) (by decide) {3,2,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314131412v4 : LeafCertificates.Entry :=
  ⟨"c16-314131412",PortBatch.entry314131412.tree,4,false,12,LeafCertificates.tail PortBatch.entry314131412.tree 4 false g2297 28 12
    (by exact @PortBatch.case314131412) (by exact @boundg2297) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314131412v5 : LeafCertificates.Entry :=
  ⟨"c16-314131412",PortBatch.entry314131412.tree,5,false,12,LeafCertificates.tail PortBatch.entry314131412.tree 5 false g2297 28 12
    (by exact @PortBatch.case314131412) (by exact @boundg2297) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314131412v6 : LeafCertificates.Entry :=
  ⟨"c16-314131412",PortBatch.entry314131412.tree,6,false,12,LeafCertificates.tail PortBatch.entry314131412.tree 6 false g2297 28 12
    (by exact @PortBatch.case314131412) (by exact @boundg2297) (by decide) {6,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314131412v7 : LeafCertificates.Entry :=
  ⟨"c16-314131412",PortBatch.entry314131412.tree,7,true,6,LeafCertificates.tail PortBatch.entry314131412.tree 7 true g2301 24 6
    (by exact @PortBatch.case314131412) (by exact @boundg2301) (by decide) {7,2,8,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2305 : Universal (edge g2305) 28 :=
  by_window ([g2305p2] : List (Rule (edge g2305))).get 28 0 14 (by decide) (by decide)

theorem boundg2307 : Universal (edge g2307) 20 :=
  combine_pieces g2307 g2308 g253 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inl 10]).get
    20 6 (by exact @boundg2308) (by exact @boundg253) (by decide) (by decide)

noncomputable def a113 : PortOrder.Rule (edge g2311) :=
  PortOrder.labelled g2311 (PortOrder.four 0 10 3 0) (PortOrder.four 0 12 3 0) (PortOrder.four 0 12 13 0)
    (PortOrder.forests g3 g2312 g26 g3) (PortOrder.four_bounds g3 g2312 g26 g3 (by exact @boundg3) (by exact @boundg2312) (by exact @boundg26) (by exact @boundg3))
    a113roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2311.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2312 g26 g3) p)) (a113roles e.1) (a113roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site314131412v15 : LeafCertificates.Entry :=
  ⟨"c16-314131412",PortBatch.entry314131412.tree,15,true,12,LeafCertificates.tail PortBatch.entry314131412.tree 15 true g2289 28 12
    (by exact @PortBatch.case314131412) (by exact @boundg2289) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2326 : Universal (edge g2326) 13 :=
  ScoreSeed.by_scores ([g2326p2, g2326p1] : List (Rule (edge g2326))).get 13 6 7 (by decide) (PortOrder.turn_middle (D:=edge g2326) (E:=edge g2327) (by decide) middle291 (by decide))

noncomputable def site314892748v8 : LeafCertificates.Entry :=
  ⟨"c16-314892748",PortBatch.entry314892748.tree,8,false,11,LeafCertificates.tail PortBatch.entry314892748.tree 8 false g1955 27 11
    (by exact @PortBatch.case314892748) (by exact @boundg1955) (by decide) {8,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314892748v9 : LeafCertificates.Entry :=
  ⟨"c16-314892748",PortBatch.entry314892748.tree,9,false,11,LeafCertificates.tail PortBatch.entry314892748.tree 9 false g1955 27 11
    (by exact @PortBatch.case314892748) (by exact @boundg1955) (by decide) {9,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2331 : Universal (edge g2331) 18 :=
  combine_pieces g2331 g2332 g253 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inl 10]).get
    18 6 (by exact @boundg2332) (by exact @boundg253) (by decide) (by decide)

def g2342p2 : Rule (edge g2342) :=
  labelled_rule g2342 g3 g2348 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg2348) (by decide) (by decide)

theorem boundg2354 : Universal (edge g2354) 16 :=
  combine_pieces g2354 g2355 g593 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @boundg2355) (by exact @boundg593) (by decide) (by decide)

theorem boundg2370 : Universal (edge g2370) 28 :=
  by_window ([g2370p1] : List (Rule (edge g2370))).get 28 0 14 (by decide) (by decide)

theorem boundg2382 : Universal (edge g2382) 28 :=
  by_window ([g2382p1] : List (Rule (edge g2382))).get 28 0 14 (by decide) (by decide)

theorem boundg2390 : Universal (edge g2390) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2390))).get ([a117] : List (PortOrder.Rule (edge g2390))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site320019001v7 : LeafCertificates.Entry :=
  ⟨"c16-320019001",PortBatch.entry320019001.tree,7,true,12,LeafCertificates.tail PortBatch.entry320019001.tree 7 true g2394 28 12
    (by exact @PortBatch.case320019001) (by exact @boundg2394) (by decide) {7,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320019001v8 : LeafCertificates.Entry :=
  ⟨"c16-320019001",PortBatch.entry320019001.tree,8,true,12,LeafCertificates.tail PortBatch.entry320019001.tree 8 true g2394 28 12
    (by exact @PortBatch.case320019001) (by exact @boundg2394) (by decide) {8,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320019001v9 : LeafCertificates.Entry :=
  ⟨"c16-320019001",PortBatch.entry320019001.tree,9,true,5,LeafCertificates.tail PortBatch.entry320019001.tree 9 true g2396 22 5
    (by exact @PortBatch.case320019001) (by exact @boundg2396) (by decide) {9,0,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320019001v10 : LeafCertificates.Entry :=
  ⟨"c16-320019001",PortBatch.entry320019001.tree,10,false,6,LeafCertificates.tail PortBatch.entry320019001.tree 10 false g2397 24 6
    (by exact @PortBatch.case320019001) (by exact @boundg2397) (by decide) {10,9,11,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2400 : Universal (edge g2400) 28 :=
  LeafCertificates.relabel g2400 g2394 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2394) (by decide)

noncomputable def site320019028v3 : LeafCertificates.Entry :=
  ⟨"c16-320019028",PortBatch.entry320019028.tree,3,false,6,LeafCertificates.tail PortBatch.entry320019028.tree 3 false g2403 24 6
    (by exact @PortBatch.case320019028) (by exact @boundg2403) (by decide) {3,2,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320019028v6 : LeafCertificates.Entry :=
  ⟨"c16-320019028",PortBatch.entry320019028.tree,6,false,6,LeafCertificates.tail PortBatch.entry320019028.tree 6 false g2409 24 6
    (by exact @PortBatch.case320019028) (by exact @boundg2409) (by decide) {6,1,7,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320019028v7 : LeafCertificates.Entry :=
  ⟨"c16-320019028",PortBatch.entry320019028.tree,7,true,12,LeafCertificates.tail PortBatch.entry320019028.tree 7 true g2411 28 12
    (by exact @PortBatch.case320019028) (by exact @boundg2411) (by decide) {7,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320019028v8 : LeafCertificates.Entry :=
  ⟨"c16-320019028",PortBatch.entry320019028.tree,8,true,12,LeafCertificates.tail PortBatch.entry320019028.tree 8 true g2411 28 12
    (by exact @PortBatch.case320019028) (by exact @boundg2411) (by decide) {8,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2413 : Universal (edge g2413) 24 :=
  LeafCertificates.relabel g2413 g2403 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2403) (by decide)

noncomputable def site320019028v11 : LeafCertificates.Entry :=
  ⟨"c16-320019028",PortBatch.entry320019028.tree,11,false,11,LeafCertificates.tail PortBatch.entry320019028.tree 11 false g2414 27 11
    (by exact @PortBatch.case320019028) (by exact @boundg2414) (by decide) {11,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320019028v12 : LeafCertificates.Entry :=
  ⟨"c16-320019028",PortBatch.entry320019028.tree,12,false,11,LeafCertificates.tail PortBatch.entry320019028.tree 12 false g2414 27 11
    (by exact @PortBatch.case320019028) (by exact @boundg2414) (by decide) {12,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2415 : Universal (edge g2415) 24 :=
  LeafCertificates.relabel g2415 g2409 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2409) (by decide)

theorem boundg2416 : Universal (edge g2416) 28 :=
  LeafCertificates.relabel g2416 g2411 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2411) (by decide)

noncomputable def a122 : PortOrder.Rule (edge g2419) :=
  PortOrder.labelled g2419 (PortOrder.four 0 11 2 0) (PortOrder.four 0 13 2 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g3 g2420 g24 g3) (PortOrder.four_bounds g3 g2420 g24 g3 (by exact @boundg3) (by exact @boundg2420) (by exact @boundg24) (by exact @boundg3))
    a122roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2419.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2420 g24 g3) p)) (a122roles e.1) (a122roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site320019029v6 : LeafCertificates.Entry :=
  ⟨"c16-320019029",PortBatch.entry320019029.tree,6,false,6,LeafCertificates.tail PortBatch.entry320019029.tree 6 false g2421 24 6
    (by exact @PortBatch.case320019029) (by exact @boundg2421) (by decide) {6,1,7,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2424 : Universal (edge g2424) 28 :=
  by_window ([g2424p1] : List (Rule (edge g2424))).get 28 14 0 (by decide) (by decide)

noncomputable def site320019029v11 : LeafCertificates.Entry :=
  ⟨"c16-320019029",PortBatch.entry320019029.tree,11,true,12,LeafCertificates.tail PortBatch.entry320019029.tree 11 true g2428 28 12
    (by exact @PortBatch.case320019029) (by exact @boundg2428) (by decide) {11,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320019029v12 : LeafCertificates.Entry :=
  ⟨"c16-320019029",PortBatch.entry320019029.tree,12,true,12,LeafCertificates.tail PortBatch.entry320019029.tree 12 true g2428 28 12
    (by exact @PortBatch.case320019029) (by exact @boundg2428) (by decide) {12,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2441 : Universal (edge g2441) 13 :=
  combine_pieces g2441 g2442 g253 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg2442) (by exact @boundg253) (by decide) (by decide)

theorem boundg2443 : Universal (edge g2443) 24 :=
  combine_pieces g2443 g2444 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2444) (by exact @boundg24) (by decide) (by decide)

theorem boundg2446 : Universal (edge g2446) 28 :=
  by_window ([g2446p1] : List (Rule (edge g2446))).get 28 0 14 (by decide) (by decide)

noncomputable def site320113264v9 : LeafCertificates.Entry :=
  ⟨"c16-320113264",PortBatch.entry320113264.tree,9,false,7,LeafCertificates.tail PortBatch.entry320113264.tree 9 false g2448 24 7
    (by exact @PortBatch.case320113264) (by exact @boundg2448) (by decide) {9,0,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113264v11 : LeafCertificates.Entry :=
  ⟨"c16-320113264",PortBatch.entry320113264.tree,11,false,12,LeafCertificates.tail PortBatch.entry320113264.tree 11 false g2453 28 12
    (by exact @PortBatch.case320113264) (by exact @boundg2453) (by decide) {11,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2455 : Universal (edge g2455) 28 :=
  LeafCertificates.relabel g2455 g2428 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg2428) (by decide)

theorem boundg2458 : Universal (edge g2458) 24 :=
  combine_pieces g2458 g2459 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2459) (by exact @boundg24) (by decide) (by decide)

noncomputable def site320113268v6 : LeafCertificates.Entry :=
  ⟨"c16-320113268",PortBatch.entry320113268.tree,6,true,6,LeafCertificates.tail PortBatch.entry320113268.tree 6 true g2463 24 6
    (by exact @PortBatch.case320113268) (by exact @boundg2463) (by decide) {6,1,7,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113268v7 : LeafCertificates.Entry :=
  ⟨"c16-320113268",PortBatch.entry320113268.tree,7,false,12,LeafCertificates.tail PortBatch.entry320113268.tree 7 false g2468 28 12
    (by exact @PortBatch.case320113268) (by exact @boundg2468) (by decide) {7,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113268v8 : LeafCertificates.Entry :=
  ⟨"c16-320113268",PortBatch.entry320113268.tree,8,false,12,LeafCertificates.tail PortBatch.entry320113268.tree 8 false g2468 28 12
    (by exact @PortBatch.case320113268) (by exact @boundg2468) (by decide) {8,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2470 : Universal (edge g2470) 27 :=
  ScoreSeed.by_scores ([g2470p0, g2470p1] : List (Rule (edge g2470))).get 27 13 14 (by decide) (PortOrder.turn_middle (D:=edge g2470) (E:=edge g2471) (by decide) middle298 (by decide))

theorem boundg2475 : Universal (edge g2475) 22 :=
  by_window ([g2475p1] : List (Rule (edge g2475))).get 22 0 11 (by decide) (by decide)

theorem boundg2477 : Universal (edge g2477) 27 :=
  LeafCertificates.relabel g2477 g2414 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg2414) (by decide)

noncomputable def site320113304v6 : LeafCertificates.Entry :=
  ⟨"c16-320113304",PortBatch.entry320113304.tree,6,true,6,LeafCertificates.tail PortBatch.entry320113304.tree 6 true g2483 24 6
    (by exact @PortBatch.case320113304) (by exact @boundg2483) (by decide) {6,1,7,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2486p1 : Rule (edge g2486) :=
  labelled_rule g2486 g3 g2487 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg2487) (by decide) (by decide)

noncomputable def site320113304v9 : LeafCertificates.Entry :=
  ⟨"c16-320113304",PortBatch.entry320113304.tree,9,false,7,LeafCertificates.tail PortBatch.entry320113304.tree 9 false g2488 24 7
    (by exact @PortBatch.case320113304) (by exact @boundg2488) (by decide) {9,0,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113304v11 : LeafCertificates.Entry :=
  ⟨"c16-320113304",PortBatch.entry320113304.tree,11,false,12,LeafCertificates.tail PortBatch.entry320113304.tree 11 false g2493 28 12
    (by exact @PortBatch.case320113304) (by exact @boundg2493) (by decide) {11,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2505p0 : Rule (edge g2505) :=
  labelled_rule g2505 g2507 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg2507) (by exact @boundg3) (by decide) (by decide)

theorem boundg2509 : Universal (edge g2509) 22 :=
  combine_pieces g2509 g2510 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    22 3 (by exact @boundg2510) (by exact @boundg26) (by decide) (by decide)

def g2514p11 : Rule (edge g2514) :=
  labelled_rule g2514 g3 g2518 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg2518) (by decide) (by decide)

def g2531p3 : Rule (edge g2531) :=
  labelled_rule g2531 g13 g2533 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg13) (by exact @boundg2533) (by decide) (by decide)

def g2528p2 : Rule (edge g2528) :=
  labelled_rule g2528 g1075 g1774 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @boundg1075) (by exact @boundg1774) (by decide) (by decide)

theorem boundg2542 : Universal (edge g2542) 16 :=
  by_window ([g2542p6, g2542p0, g2542p2, g2542p4] : List (Rule (edge g2542))).get 16 0 8 (by decide) (by decide)

def g2552p3 : Rule (edge g2552) :=
  labelled_rule g2552 g3 g2533 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg2533) (by decide) (by decide)

def g2559p6 : Rule (edge g2559) :=
  labelled_rule g2559 g2522 g2560 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 11 (by exact @boundg2522) (by exact @boundg2560) (by decide) (by decide)

def g2559p11 : Rule (edge g2559) :=
  labelled_rule g2559 g3 g2562 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg3) (by exact @boundg2562) (by decide) (by decide)

theorem boundg2565 : Universal (edge g2565) 24 :=
  combine_pieces g2565 g2566 g45 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2566) (by exact @boundg45) (by decide) (by decide)

noncomputable def site326495930v3 : LeafCertificates.Entry :=
  ⟨"c16-326495930",PortBatch.entry326495930.tree,3,true,9,LeafCertificates.tail PortBatch.entry326495930.tree 3 true g2567 26 9
    (by exact @PortBatch.case326495930) (by exact @boundg2567) (by decide) {3,2,4}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site326495930v4 : LeafCertificates.Entry :=
  ⟨"c16-326495930",PortBatch.entry326495930.tree,4,false,12,LeafCertificates.tail PortBatch.entry326495930.tree 4 false g2570 28 12
    (by exact @PortBatch.case326495930) (by exact @boundg2570) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site326495930v6 : LeafCertificates.Entry :=
  ⟨"c16-326495930",PortBatch.entry326495930.tree,6,true,12,LeafCertificates.tail PortBatch.entry326495930.tree 6 true g2574 28 12
    (by exact @PortBatch.case326495930) (by exact @boundg2574) (by decide) {6,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site326495930v7 : LeafCertificates.Entry :=
  ⟨"c16-326495930",PortBatch.entry326495930.tree,7,true,12,LeafCertificates.tail PortBatch.entry326495930.tree 7 true g2574 28 12
    (by exact @PortBatch.case326495930) (by exact @boundg2574) (by decide) {7,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site326495930v8 : LeafCertificates.Entry :=
  ⟨"c16-326495930",PortBatch.entry326495930.tree,8,true,12,LeafCertificates.tail PortBatch.entry326495930.tree 8 true g2574 28 12
    (by exact @PortBatch.case326495930) (by exact @boundg2574) (by decide) {8,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2576 : Universal (edge g2576) 26 :=
  LeafCertificates.relabel g2576 g2567 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2567) (by decide)

theorem boundg2577 : Universal (edge g2577) 28 :=
  LeafCertificates.relabel g2577 g2570 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2570) (by decide)

theorem boundg2579 : Universal (edge g2579) 28 :=
  LeafCertificates.relabel g2579 g2574 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2574) (by decide)

noncomputable def site326495956v3 : LeafCertificates.Entry :=
  ⟨"c16-326495956",PortBatch.entry326495956.tree,3,false,9,LeafCertificates.tail PortBatch.entry326495956.tree 3 false g2582 26 9
    (by exact @PortBatch.case326495956) (by exact @boundg2582) (by decide) {3,2,4}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2586 : Universal (edge g2586) 27 :=
  ScoreSeed.by_scores ([g2586p1, g2586p0] : List (Rule (edge g2586))).get 27 13 14 (by decide) (PortOrder.turn_middle (D:=edge g2586) (E:=edge g2587) (by decide) middle301 (by decide))

theorem boundg2592 : Universal (edge g2592) 11 :=
  combine_pieces g2592 g2593 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @boundg2593) (by exact @boundg26) (by decide) (by decide)

theorem boundg2598 : Universal (edge g2598) 26 :=
  LeafCertificates.relabel g2598 g2582 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2582) (by decide)

noncomputable def site326495960v3 : LeafCertificates.Entry :=
  ⟨"c16-326495960",PortBatch.entry326495960.tree,3,false,9,LeafCertificates.tail PortBatch.entry326495960.tree 3 false g2567 26 9
    (by exact @PortBatch.case326495960) (by exact @boundg2567) (by decide) {3,2,4}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2604p1 : Rule (edge g2604) :=
  labelled_rule g2604 g2606 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg2606) (by exact @boundg3) (by decide) (by decide)

noncomputable def site326495960v11 : LeafCertificates.Entry :=
  ⟨"c16-326495960",PortBatch.entry326495960.tree,11,true,12,LeafCertificates.tail PortBatch.entry326495960.tree 11 true g2616 28 12
    (by exact @PortBatch.case326495960) (by exact @boundg2616) (by decide) {11,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site326495960v13 : LeafCertificates.Entry :=
  ⟨"c16-326495960",PortBatch.entry326495960.tree,13,false,12,LeafCertificates.tail PortBatch.entry326495960.tree 13 false g2621 28 12
    (by exact @PortBatch.case326495960) (by exact @boundg2621) (by decide) {13,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site326495960v14 : LeafCertificates.Entry :=
  ⟨"c16-326495960",PortBatch.entry326495960.tree,14,false,12,LeafCertificates.tail PortBatch.entry326495960.tree 14 false g2621 28 12
    (by exact @PortBatch.case326495960) (by exact @boundg2621) (by decide) {14,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site326495960v15 : LeafCertificates.Entry :=
  ⟨"c16-326495960",PortBatch.entry326495960.tree,15,false,12,LeafCertificates.tail PortBatch.entry326495960.tree 15 false g2621 28 12
    (by exact @PortBatch.case326495960) (by exact @boundg2621) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site327143148v2 : LeafCertificates.Entry :=
  ⟨"c16-327143148",PortBatch.entry327143148.tree,2,false,3,LeafCertificates.tail PortBatch.entry327143148.tree 2 false g2624 22 3
    (by exact @PortBatch.case327143148) (by exact @boundg2624) (by decide) {2,1,3,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2626 : Universal (edge g2626) 12 :=
  LeafCertificates.relabel g2626 g2312 ([5, 0, 1, 9, 6, 7, 8, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg2312) (by decide)

noncomputable def site327143148v6 : LeafCertificates.Entry :=
  ⟨"c16-327143148",PortBatch.entry327143148.tree,6,false,6,LeafCertificates.tail PortBatch.entry327143148.tree 6 false g2627 24 6
    (by exact @PortBatch.case327143148) (by exact @boundg2627) (by decide) {6,1,7,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site327143148v7 : LeafCertificates.Entry :=
  ⟨"c16-327143148",PortBatch.entry327143148.tree,7,true,12,LeafCertificates.tail PortBatch.entry327143148.tree 7 true g2629 28 12
    (by exact @PortBatch.case327143148) (by exact @boundg2629) (by decide) {7,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site327143148v8 : LeafCertificates.Entry :=
  ⟨"c16-327143148",PortBatch.entry327143148.tree,8,true,12,LeafCertificates.tail PortBatch.entry327143148.tree 8 true g2629 28 12
    (by exact @PortBatch.case327143148) (by exact @boundg2629) (by decide) {8,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2630 : Universal (edge g2630) 22 :=
  LeafCertificates.relabel g2630 g2624 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2624) (by decide)

theorem boundg2632 : Universal (edge g2632) 24 :=
  LeafCertificates.relabel g2632 g2627 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2627) (by decide)

theorem boundg2633 : Universal (edge g2633) 28 :=
  LeafCertificates.relabel g2633 g2629 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2629) (by decide)

noncomputable def site329254634v3 : LeafCertificates.Entry :=
  ⟨"c16-329254634",PortBatch.entry329254634.tree,3,true,10,LeafCertificates.tail PortBatch.entry329254634.tree 3 true g2636 26 10
    (by exact @PortBatch.case329254634) (by exact @boundg2636) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254634v4 : LeafCertificates.Entry :=
  ⟨"c16-329254634",PortBatch.entry329254634.tree,4,true,10,LeafCertificates.tail PortBatch.entry329254634.tree 4 true g2636 26 10
    (by exact @PortBatch.case329254634) (by exact @boundg2636) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254634v5 : LeafCertificates.Entry :=
  ⟨"c16-329254634",PortBatch.entry329254634.tree,5,true,10,LeafCertificates.tail PortBatch.entry329254634.tree 5 true g2636 26 10
    (by exact @PortBatch.case329254634) (by exact @boundg2636) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254634v6 : LeafCertificates.Entry :=
  ⟨"c16-329254634",PortBatch.entry329254634.tree,6,true,10,LeafCertificates.tail PortBatch.entry329254634.tree 6 true g2636 26 10
    (by exact @PortBatch.case329254634) (by exact @boundg2636) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2661 : Universal (edge g2661) 15 :=
  ScoreSeed.by_scores ([g2661p4, g2661p0, g2661p2] : List (Rule (edge g2661))).get 15 6 7 (by decide) middle307

noncomputable def site329254946v3 : LeafCertificates.Entry :=
  ⟨"c16-329254946",PortBatch.entry329254946.tree,3,true,12,LeafCertificates.tail PortBatch.entry329254946.tree 3 true g2676 28 12
    (by exact @PortBatch.case329254946) (by exact @boundg2676) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254946v4 : LeafCertificates.Entry :=
  ⟨"c16-329254946",PortBatch.entry329254946.tree,4,true,12,LeafCertificates.tail PortBatch.entry329254946.tree 4 true g2676 28 12
    (by exact @PortBatch.case329254946) (by exact @boundg2676) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254946v5 : LeafCertificates.Entry :=
  ⟨"c16-329254946",PortBatch.entry329254946.tree,5,true,12,LeafCertificates.tail PortBatch.entry329254946.tree 5 true g2676 28 12
    (by exact @PortBatch.case329254946) (by exact @boundg2676) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254946v6 : LeafCertificates.Entry :=
  ⟨"c16-329254946",PortBatch.entry329254946.tree,6,true,12,LeafCertificates.tail PortBatch.entry329254946.tree 6 true g2676 28 12
    (by exact @PortBatch.case329254946) (by exact @boundg2676) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254946v9 : LeafCertificates.Entry :=
  ⟨"c16-329254946",PortBatch.entry329254946.tree,9,true,0,LeafCertificates.tail PortBatch.entry329254946.tree 9 true g2682 20 0
    (by exact @PortBatch.case329254946) (by exact @boundg2682) (by decide) {9,0,10,11,12,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2683 : Universal (edge g2683) 28 :=
  LeafCertificates.relabel g2683 g2676 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2676) (by decide)

def g2702p3 : Rule (edge g2702) :=
  labelled_rule g2702 g2705 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 0 (by exact @boundg2705) (by exact @boundg3) (by decide) (by decide)

noncomputable def site329255004v15 : LeafCertificates.Entry :=
  ⟨"c16-329255004",PortBatch.entry329255004.tree,15,false,10,LeafCertificates.tail PortBatch.entry329255004.tree 15 false g2713 26 10
    (by exact @PortBatch.case329255004) (by exact @boundg2713) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
