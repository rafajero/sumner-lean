import Sumner_LeafCertificates
import Sumner_PureSites03
import Sumner_PureSitesLayer01x06
import Sumner_PureSitesLayer01x08
import Sumner_PureSitesLayer01x10
import Sumner_PureSitesLayer01x12
import Sumner_PureSitesLayer01x13
import Sumner_PureSitesLayer01x14
import Sumner_PureSitesLayer01x15
import Sumner_PureSitesLayer01x16
import Sumner_PureSitesLayer01x17
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer02x05
import Sumner_PureSitesLayer03x04
import Sumner_PureSitesLayer03x05
import Sumner_PureSitesLayer04x04
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer05x02
import Sumner_PureSitesLayer05x03

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg2205 : Universal (edge g2205) 6 :=
  LeafCertificates.relabel g2205 g2189 ([5, 4, 1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg2189) (by decide)

theorem boundg2207 : Universal (edge g2207) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2207))).get ([a102] : List (PortOrder.Rule (edge g2207))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg2209 : Universal (edge g2209) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2209))).get ([a103] : List (PortOrder.Rule (edge g2209))).get 26 13 (by decide) (by decide) (by decide)

theorem boundg2218 : Universal (edge g2218) 16 :=
  LeafCertificates.relabel g2218 g2194 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg2194) (by decide)

theorem boundg2220 : Universal (edge g2220) 17 :=
  combine_pieces g2220 g2221 g2222 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 10 (by exact @boundg2221) (by exact @boundg2222) (by decide) (by decide)

theorem boundg2224 : Universal (edge g2224) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2224))).get ([a106] : List (PortOrder.Rule (edge g2224))).get 22 11 (by decide) (by decide) (by decide)

noncomputable def site313775104v8 : LeafCertificates.Entry :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,8,false,12,LeafCertificates.tail PortBatch.entry313775104.tree 8 false g2230 28 12
    (by exact @PortBatch.case313775104) (by exact @boundg2230) (by decide) {8,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site313775104v9 : LeafCertificates.Entry :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,9,false,12,LeafCertificates.tail PortBatch.entry313775104.tree 9 false g2230 28 12
    (by exact @PortBatch.case313775104) (by exact @boundg2230) (by decide) {9,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site313775104v10 : LeafCertificates.Entry :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,10,false,12,LeafCertificates.tail PortBatch.entry313775104.tree 10 false g2230 28 12
    (by exact @PortBatch.case313775104) (by exact @boundg2230) (by decide) {10,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2234 : Universal (edge g2234) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2234))).get ([a108] : List (PortOrder.Rule (edge g2234))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site314065084v0 : LeafCertificates.Entry :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,0,true,2,LeafCertificates.tail PortBatch.entry314065084.tree 0 true g2239 19 2
    (by exact @PortBatch.case314065084) (by exact @boundg2239) (by decide) {0,1,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2244 : Universal (edge g2244) 16 :=
  LeafCertificates.relabel g2244 g2177 ([1, 0, 9, 8, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg2177) (by decide)

theorem boundg2248 : Universal (edge g2248) 15 :=
  LeafCertificates.relabel g2248 g2180 ([1, 0, 9, 8, 10, 11, 12, 13, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg2180) (by decide)

theorem boundg2253 : Universal (edge g2253) 24 :=
  combine_pieces g2253 g2254 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2254) (by exact @boundg24) (by decide) (by decide)

noncomputable def site314065084v10 : LeafCertificates.Entry :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,10,false,1,LeafCertificates.tail PortBatch.entry314065084.tree 10 false g2259 18 1
    (by exact @PortBatch.case314065084) (by exact @boundg2259) (by decide) {10,0,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def a109 : PortOrder.Rule (edge g2263) :=
  PortOrder.labelled g2263 (PortOrder.four 0 2 7 0) (PortOrder.four 0 2 8 0) (PortOrder.four 0 9 8 0)
    (PortOrder.forests g3 g45 g2264 g3) (PortOrder.four_bounds g3 g45 g2264 g3 (by exact @boundg3) (by exact @boundg45) (by exact @boundg2264) (by exact @boundg3))
    a109roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2263.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g45 g2264 g3) p)) (a109roles e.1) (a109roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2265 : Universal (edge g2265) 22 :=
  LeafCertificates.relabel g2265 g2108 ([9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg2108) (by decide)

theorem boundg2268 : Universal (edge g2268) 19 :=
  combine_pieces g2268 g2269 g99 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 10 (by exact @boundg2269) (by exact @boundg99) (by decide) (by decide)

noncomputable def site314128340v1 : LeafCertificates.Entry :=
  ⟨"c16-314128340",PortBatch.entry314128340.tree,1,true,3,LeafCertificates.tail PortBatch.entry314128340.tree 1 true g2270 20 3
    (by exact @PortBatch.case314128340) (by exact @boundg2270) (by decide) {1,0,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2280p7 : Rule (edge g2280) :=
  labelled_rule g2280 g2281 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg2281) (by exact @boundg3) (by decide) (by decide)

theorem boundg2286 : Universal (edge g2286) 18 :=
  combine_pieces g2286 g2287 g105 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 6 (by exact @boundg2287) (by exact @boundg105) (by decide) (by decide)

theorem boundg2290 : Universal (edge g2290) 12 :=
  combine_pieces g2290 g2291 g92 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 4 (by exact @boundg2291) (by exact @boundg92) (by decide) (by decide)

theorem boundg2292 : Universal (edge g2292) 17 :=
  combine_pieces g2292 g2269 g1914 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 8 (by exact @boundg2269) (by exact @boundg1914) (by decide) (by decide)

noncomputable def site314131412v1 : LeafCertificates.Entry :=
  ⟨"c16-314131412",PortBatch.entry314131412.tree,1,true,3,LeafCertificates.tail PortBatch.entry314131412.tree 1 true g2293 20 3
    (by exact @PortBatch.case314131412) (by exact @boundg2293) (by decide) {1,0,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314131412v2 : LeafCertificates.Entry :=
  ⟨"c16-314131412",PortBatch.entry314131412.tree,2,false,0,LeafCertificates.tail PortBatch.entry314131412.tree 2 false g2294 16 0
    (by exact @PortBatch.case314131412) (by exact @boundg2294) (by decide) {2,1,3,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2299 : Universal (edge g2299) 18 :=
  combine_pieces g2299 g2300 g253 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inl 9]).get
    18 6 (by exact @boundg2300) (by exact @boundg253) (by decide) (by decide)

def g2302p0 : Rule (edge g2302) :=
  labelled_rule g2302 g3 g2303 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg3) (by exact @boundg2303) (by decide) (by decide)

theorem boundg2310 : Universal (edge g2310) 22 :=
  LeafCertificates.relabel g2310 g2053 ([9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11]).get false (by decide) (by decide) (by exact @boundg2053) (by decide)

theorem boundg2316 : Universal (edge g2316) 19 :=
  combine_pieces g2316 g2317 g26 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 3 (by exact @boundg2317) (by exact @boundg26) (by decide) (by decide)

def g2322p1 : Rule (edge g2322) :=
  labelled_rule g2322 g2324 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg2324) (by exact @boundg3) (by decide) (by decide)

theorem boundg2334 : Universal (edge g2334) 10 :=
  combine_pieces g2334 g1926 g1107 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 5 (by exact @boundg1926) (by exact @boundg1107) (by decide) (by decide)

theorem boundg2337 : Universal (edge g2337) 20 :=
  ScoreSeed.by_scores ([g2337p1, g2337p2] : List (Rule (edge g2337))).get 20 9 12 (by decide) (PortOrder.turn_middle (D:=edge g2337) (E:=edge g2338) (by decide) middle293 (by decide))

def g2342p1 : Rule (edge g2342) :=
  labelled_rule g2342 g2344 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg2344) (by exact @boundg3) (by decide) (by decide)

def g2349p1 : Rule (edge g2349) :=
  labelled_rule g2349 g2350 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg2350) (by exact @boundg3) (by decide) (by decide)

theorem boundg2359 : Universal (edge g2359) 9 :=
  combine_pieces g2359 g2360 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    8 3 (by exact @boundg2360) (by exact @boundg26) (by decide) (by decide)

noncomputable def site318015378v0 : LeafCertificates.Entry :=
  ⟨"c16-318015378",PortBatch.entry318015378.tree,0,true,3,LeafCertificates.tail PortBatch.entry318015378.tree 0 true g2362 20 3
    (by exact @PortBatch.case318015378) (by exact @boundg2362) (by decide) {0,1,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2365 : Universal (edge g2365) 18 :=
  LeafCertificates.relabel g2365 g1730 ([14, 1, 2, 3, 4, 0, 7, 6, 5, 9, 8, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @boundg1730) (by decide)

theorem boundg2372 : Universal (edge g2372) 28 :=
  LeafCertificates.relabel g2372 g1719 ([1, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg1719) (by decide)

noncomputable def site318015378v7 : LeafCertificates.Entry :=
  ⟨"c16-318015378",PortBatch.entry318015378.tree,7,true,2,LeafCertificates.tail PortBatch.entry318015378.tree 7 true g2373 20 2
    (by exact @PortBatch.case318015378) (by exact @boundg2373) (by decide) {7,1,8,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2378 : Universal (edge g2378) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2378))).get ([a114] : List (PortOrder.Rule (edge g2378))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg2387 : Universal (edge g2387) 22 :=
  LeafCertificates.relabel g2387 g2019 ([4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg2019) (by decide)

theorem boundg2389 : Universal (edge g2389) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2389))).get ([a116] : List (PortOrder.Rule (edge g2389))).get 24 12 (by decide) (by decide) (by decide)

theorem boundg2392 : Universal (edge g2392) 24 :=
  combine_pieces g2392 g2393 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2393) (by exact @boundg24) (by decide) (by decide)

theorem boundg2395 : Universal (edge g2395) 14 :=
  LeafCertificates.relabel g2395 g2049 ([7, 2, 1, 3, 4, 6, 5, 0, 11, 12, 13, 8, 9, 10]).get false (by decide) (by decide) (by exact @boundg2049) (by decide)

def g2404p1 : Rule (edge g2404) :=
  labelled_rule g2404 g2405 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg2405) (by exact @boundg3) (by decide) (by decide)

noncomputable def a120 : PortOrder.Rule (edge g2406) :=
  PortOrder.labelled g2406 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g3 g24 g2408 g3) (PortOrder.four_bounds g3 g24 g2408 g3 (by exact @boundg3) (by exact @boundg24) (by exact @boundg2408) (by exact @boundg3))
    a120roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2406.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g24 g2408 g3) p)) (a120roles e.1) (a120roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a121 : PortOrder.Rule (edge g2410) :=
  PortOrder.labelled g2410 (PortOrder.four 0 9 2 0) (PortOrder.four 0 11 2 0) (PortOrder.four 0 11 11 0)
    (PortOrder.forests g3 g1363 g24 g3) (PortOrder.four_bounds g3 g1363 g24 g3 (by exact @boundg3) (by exact @boundg1363) (by exact @boundg24) (by exact @boundg3))
    a121roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2410.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1363 g24 g3) p)) (a121roles e.1) (a121roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2412 : Universal (edge g2412) 14 :=
  LeafCertificates.relabel g2412 g2077 ([0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg2077) (by decide)

noncomputable def a123 : PortOrder.Rule (edge g2422) :=
  PortOrder.labelled g2422 (PortOrder.four 0 9 2 0) (PortOrder.four 0 11 2 0) (PortOrder.four 0 11 11 0)
    (PortOrder.forests g3 g2423 g24 g3) (PortOrder.four_bounds g3 g2423 g24 g3 (by exact @boundg3) (by exact @boundg2423) (by exact @boundg24) (by exact @boundg3))
    a123roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2422.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2423 g24 g3) p)) (a123roles e.1) (a123roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2426 : Universal (edge g2426) 22 :=
  combine_pieces g2426 g2427 g52 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inl 9, .inl 10, .inl 11]).get
    22 4 (by exact @boundg2427) (by exact @boundg52) (by decide) (by decide)

theorem boundg2429 : Universal (edge g2429) 12 :=
  LeafCertificates.relabel g2429 g2408 ([0, 4, 5, 6, 7, 8, 9, 10, 2, 1, 3]).get true (by decide) (by decide) (by exact @boundg2408) (by decide)

theorem boundg2431 : Universal (edge g2431) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2431))).get ([a125] : List (PortOrder.Rule (edge g2431))).get 24 12 (by decide) (by decide) (by decide)

noncomputable def site320019029v14 : LeafCertificates.Entry :=
  ⟨"c16-320019029",PortBatch.entry320019029.tree,14,false,12,LeafCertificates.tail PortBatch.entry320019029.tree 14 false g2433 28 12
    (by exact @PortBatch.case320019029) (by exact @boundg2433) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320019029v15 : LeafCertificates.Entry :=
  ⟨"c16-320019029",PortBatch.entry320019029.tree,15,false,12,LeafCertificates.tail PortBatch.entry320019029.tree 15 false g2433 28 12
    (by exact @PortBatch.case320019029) (by exact @boundg2433) (by decide) {15,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2438 : Universal (edge g2438) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2438))).get ([a126] : List (PortOrder.Rule (edge g2438))).get 24 12 (by decide) (by decide) (by decide)

theorem boundg2445 : Universal (edge g2445) 11 :=
  LeafCertificates.relabel g2445 g1363 ([0, 1, 2, 3, 4, 6, 5, 7, 8]).get true (by decide) (by decide) (by exact @boundg1363) (by decide)

theorem boundg2451 : Universal (edge g2451) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2451))).get ([a129] : List (PortOrder.Rule (edge g2451))).get 26 13 (by decide) (by decide) (by decide)

noncomputable def site320113268v0 : LeafCertificates.Entry :=
  ⟨"c16-320113268",PortBatch.entry320113268.tree,0,true,0,LeafCertificates.tail PortBatch.entry320113268.tree 0 true g2456 16 0
    (by exact @PortBatch.case320113268) (by exact @boundg2456) (by decide) {0,1,9,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2460 : Universal (edge g2460) 8 :=
  LeafCertificates.relabel g2460 g2264 ([5, 4, 6, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @boundg2264) (by decide)

def g2461p1 : Rule (edge g2461) :=
  labelled_rule g2461 g3 g2462 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg2462) (by decide) (by decide)

def g2464p9 : Rule (edge g2464) :=
  labelled_rule g2464 g3 g2465 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg2465) (by decide) (by decide)

theorem boundg2469 : Universal (edge g2469) 14 :=
  LeafCertificates.relabel g2469 g2122 ([0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @boundg2122) (by decide)

theorem boundg2473 : Universal (edge g2473) 15 :=
  LeafCertificates.relabel g2473 g2324 ([8, 1, 2, 3, 4, 5, 6, 7, 0, 13, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg2324) (by decide)

theorem boundg2480 : Universal (edge g2480) 22 :=
  combine_pieces g2480 g2089 g52 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 4 (by exact @boundg2089) (by exact @boundg52) (by decide) (by decide)

noncomputable def a132 : PortOrder.Rule (edge g2481) :=
  PortOrder.labelled g2481 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g3 g45 g2482 g3) (PortOrder.four_bounds g3 g45 g2482 g3 (by exact @boundg3) (by exact @boundg45) (by exact @boundg2482) (by exact @boundg3))
    a132roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2481.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g45 g2482 g3) p)) (a132roles e.1) (a132roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a133 : PortOrder.Rule (edge g2484) :=
  PortOrder.labelled g2484 (PortOrder.four 0 2 9 0) (PortOrder.four 0 2 11 0) (PortOrder.four 0 11 11 0)
    (PortOrder.forests g3 g45 g2485 g3) (PortOrder.four_bounds g3 g45 g2485 g3 (by exact @boundg3) (by exact @boundg45) (by exact @boundg2485) (by exact @boundg3))
    a133roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2484.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g45 g2485 g3) p)) (a133roles e.1) (a133roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2491 : Universal (edge g2491) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2491))).get ([a134] : List (PortOrder.Rule (edge g2491))).get 26 13 (by decide) (by decide) (by decide)

noncomputable def site320113308v2 : LeafCertificates.Entry :=
  ⟨"c16-320113308",PortBatch.entry320113308.tree,2,true,5,LeafCertificates.tail PortBatch.entry320113308.tree 2 true g2498 22 5
    (by exact @PortBatch.case320113308) (by exact @boundg2498) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def a135 : PortOrder.Rule (edge g2499) :=
  PortOrder.labelled g2499 (PortOrder.four 2 0 11 0) (PortOrder.four 2 0 13 0) (PortOrder.four 13 0 13 0)
    (PortOrder.forests g38 g3 g2482 g3) (PortOrder.four_bounds g38 g3 g2482 g3 (by exact @boundg38) (by exact @boundg3) (by exact @boundg2482) (by exact @boundg3))
    a135roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2499.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g38 g3 g2482 g3) p)) (a135roles e.1) (a135roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site320113308v6 : LeafCertificates.Entry :=
  ⟨"c16-320113308",PortBatch.entry320113308.tree,6,true,6,LeafCertificates.tail PortBatch.entry320113308.tree 6 true g2501 24 6
    (by exact @PortBatch.case320113308) (by exact @boundg2501) (by decide) {6,1,7,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113308v7 : LeafCertificates.Entry :=
  ⟨"c16-320113308",PortBatch.entry320113308.tree,7,false,12,LeafCertificates.tail PortBatch.entry320113308.tree 7 false g2503 28 12
    (by exact @PortBatch.case320113308) (by exact @boundg2503) (by decide) {7,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113308v8 : LeafCertificates.Entry :=
  ⟨"c16-320113308",PortBatch.entry320113308.tree,8,false,12,LeafCertificates.tail PortBatch.entry320113308.tree 8 false g2503 28 12
    (by exact @PortBatch.case320113308) (by exact @boundg2503) (by decide) {8,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2511 : Universal (edge g2511) 11 :=
  combine_pieces g2511 g11 g2131 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 7 (by exact @boundg11) (by exact @boundg2131) (by decide) (by decide)

theorem boundg2517 : Universal (edge g2517) 11 :=
  LeafCertificates.relabel g2517 g2423 ([6, 5, 7, 8, 2, 1, 0, 3, 4]).get true (by decide) (by decide) (by exact @boundg2423) (by decide)

def g2519p3 : Rule (edge g2519) :=
  labelled_rule g2519 g3 g2521 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg3) (by exact @boundg2521) (by decide) (by decide)

def g2519p6 : Rule (edge g2519) :=
  labelled_rule g2519 g2522 g2523 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @boundg2522) (by exact @boundg2523) (by decide) (by decide)

def g2528p0 : Rule (edge g2528) :=
  labelled_rule g2528 g193 g2529 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 5 (by exact @boundg193) (by exact @boundg2529) (by decide) (by decide)

def g2531p0 : Rule (edge g2531) :=
  labelled_rule g2531 g38 g2529 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg38) (by exact @boundg2529) (by decide) (by decide)

def g2543p0 : Rule (edge g2543) :=
  labelled_rule g2543 g13 g2529 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg13) (by exact @boundg2529) (by decide) (by decide)

def g2545p10 : Rule (edge g2545) :=
  labelled_rule g2545 g3 g2521 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ())]).get
    0 13 (by exact @boundg3) (by exact @boundg2521) (by decide) (by decide)

theorem boundg2554 : Universal (edge g2554) 13 :=
  combine_pieces g2554 g2521 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0]).get
    13 1 (by exact @boundg2521) (by exact @boundg13) (by decide) (by decide)

def g2556p2 : Rule (edge g2556) :=
  labelled_rule g2556 g2522 g2557 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @boundg2522) (by exact @boundg2557) (by decide) (by decide)

def g2560p2 : Rule (edge g2560) :=
  labelled_rule g2560 g26 g2557 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg26) (by exact @boundg2557) (by decide) (by decide)

theorem boundg2561 : Universal (edge g2561) 8 :=
  combine_pieces g2561 g2523 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg2523) (by exact @boundg45) (by decide) (by decide)

noncomputable def a137 : PortOrder.Rule (edge g2568) :=
  PortOrder.labelled g2568 (PortOrder.four 0 10 2 0) (PortOrder.four 0 12 2 0) (PortOrder.four 0 12 12 0)
    (PortOrder.forests g3 g2569 g38 g3) (PortOrder.four_bounds g3 g2569 g38 g3 (by exact @boundg3) (by exact @boundg2569) (by exact @boundg38) (by exact @boundg3))
    a137roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2568.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2569 g38 g3) p)) (a137roles e.1) (a137roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site326495930v5 : LeafCertificates.Entry :=
  ⟨"c16-326495930",PortBatch.entry326495930.tree,5,false,3,LeafCertificates.tail PortBatch.entry326495930.tree 5 false g2571 22 3
    (by exact @PortBatch.case326495930) (by exact @boundg2571) (by decide) {5,1,6,7,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2578 : Universal (edge g2578) 22 :=
  LeafCertificates.relabel g2578 g2571 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2571) (by decide)

noncomputable def site326495956v1 : LeafCertificates.Entry :=
  ⟨"c16-326495956",PortBatch.entry326495956.tree,1,true,0,LeafCertificates.tail PortBatch.entry326495956.tree 1 true g2581 16 0
    (by exact @PortBatch.case326495956) (by exact @boundg2581) (by decide) {1,0,2,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2583p1 : Rule (edge g2583) :=
  labelled_rule g2583 g2584 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg2584) (by exact @boundg3) (by decide) (by decide)

noncomputable def a138 : PortOrder.Rule (edge g2583) :=
  PortOrder.labelled g2583 (PortOrder.four 0 10 0 2) (PortOrder.four 0 12 0 2) (PortOrder.four 0 12 0 12)
    (PortOrder.forests g3 g2569 g3 g45) (PortOrder.four_bounds g3 g2569 g3 g45 (by exact @boundg3) (by exact @boundg2569) (by exact @boundg3) (by exact @boundg45))
    a138roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2583.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2569 g3 g45) p)) (a138roles e.1) (a138roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2594 : Universal (edge g2594) 7 :=
  LeafCertificates.relabel g2594 g2131 ([0, 4, 5, 6, 2, 1, 3]).get false (by decide) (by decide) (by exact @boundg2131) (by decide)

theorem boundg2607 : Universal (edge g2607) 15 :=
  combine_pieces g2607 g2127 g2608 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    11 8 (by exact @boundg2127) (by exact @boundg2608) (by decide) (by decide)

theorem boundg2610 : Universal (edge g2610) 22 :=
  by_window ([g2610p0] : List (Rule (edge g2610))).get 22 0 11 (by decide) (by decide)

theorem boundg2614 : Universal (edge g2614) 24 :=
  combine_pieces g2614 g2615 g38 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2615) (by exact @boundg38) (by decide) (by decide)

theorem boundg2618 : Universal (edge g2618) 21 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2618))).get ([a140, a141] : List (PortOrder.Rule (edge g2618))).get 21 10 (by decide) (by decide) (by decide)

theorem boundg2622 : Universal (edge g2622) 16 :=
  LeafCertificates.relabel g2622 g2294 ([9, 10, 11, 12, 13, 0, 1, 14, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg2294) (by decide)

theorem boundg2638 : Universal (edge g2638) 14 :=
  combine_pieces g2638 g2639 g2640 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 6 (by exact @boundg2639) (by exact @boundg2640) (by decide) (by decide)

def g2645p1 : Rule (edge g2645) :=
  labelled_rule g2645 g2648 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg2648) (by exact @boundg3) (by decide) (by decide)

theorem boundg2650 : Universal (edge g2650) 18 :=
  combine_pieces g2650 g2651 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inl 9, .inl 10]).get
    18 4 (by exact @boundg2651) (by exact @boundg6) (by decide) (by decide)

noncomputable def site329254634v14 : LeafCertificates.Entry :=
  ⟨"c16-329254634",PortBatch.entry329254634.tree,14,false,12,LeafCertificates.tail PortBatch.entry329254634.tree 14 false g2668 28 12
    (by exact @PortBatch.case329254634) (by exact @boundg2668) (by decide) {14,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254634v15 : LeafCertificates.Entry :=
  ⟨"c16-329254634",PortBatch.entry329254634.tree,15,false,12,LeafCertificates.tail PortBatch.entry329254634.tree 15 false g2668 28 12
    (by exact @PortBatch.case329254634) (by exact @boundg2668) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2673 : Universal (edge g2673) 20 :=
  by_window ([g2673p0] : List (Rule (edge g2673))).get 20 0 10 (by decide) (by decide)

theorem boundg2677 : Universal (edge g2677) 14 :=
  combine_pieces g2677 g2678 g2640 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 6 (by exact @boundg2678) (by exact @boundg2640) (by decide) (by decide)

noncomputable def site329254946v7 : LeafCertificates.Entry :=
  ⟨"c16-329254946",PortBatch.entry329254946.tree,7,false,12,LeafCertificates.tail PortBatch.entry329254946.tree 7 false g2679 28 12
    (by exact @PortBatch.case329254946) (by exact @boundg2679) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254946v8 : LeafCertificates.Entry :=
  ⟨"c16-329254946",PortBatch.entry329254946.tree,8,false,12,LeafCertificates.tail PortBatch.entry329254946.tree 8 false g2679 28 12
    (by exact @PortBatch.case329254946) (by exact @boundg2679) (by decide) {8,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2684 : Universal (edge g2684) 28 :=
  LeafCertificates.relabel g2684 g2679 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2679) (by decide)

def g2691p8 : Rule (edge g2691) :=
  labelled_rule g2691 g3 g2694 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg2694) (by decide) (by decide)

def g2695p0 : Rule (edge g2695) :=
  labelled_rule g2695 g2696 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12]).get
    15 1 (by exact @boundg2696) (by exact @boundg13) (by decide) (by decide)

theorem boundg2706 : Universal (edge g2706) 6 :=
  LeafCertificates.relabel g2706 g2640 ([4, 0, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @boundg2640) (by decide)

theorem boundg2707 : Universal (edge g2707) 10 :=
  by_window ([g2707p0, g2707p3] : List (Rule (edge g2707))).get 10 5 0 (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
