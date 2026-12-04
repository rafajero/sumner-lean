import Sumner_LeafCertificates
import Sumner_PureSites02
import Sumner_PureSitesLayer01x03
import Sumner_PureSitesLayer01x05
import Sumner_PureSitesLayer01x06
import Sumner_PureSitesLayer01x07
import Sumner_PureSitesLayer01x08
import Sumner_PureSitesLayer01x09
import Sumner_PureSitesLayer01x11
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
import Sumner_PureSitesLayer04x01
import Sumner_PureSitesLayer04x02
import Sumner_PureSitesLayer04x03
import Sumner_PureSitesLayer04x04

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def site314065084v13 : LeafCertificates.Entry :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,13,true,12,LeafCertificates.tail PortBatch.entry314065084.tree 13 true g2266 28 12
    (by exact @PortBatch.case314065084) (by exact @boundg2266) (by decide) {13,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314065084v14 : LeafCertificates.Entry :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,14,true,12,LeafCertificates.tail PortBatch.entry314065084.tree 14 true g2266 28 12
    (by exact @PortBatch.case314065084) (by exact @boundg2266) (by decide) {14,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314065084v15 : LeafCertificates.Entry :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,15,true,12,LeafCertificates.tail PortBatch.entry314065084.tree 15 true g2266 28 12
    (by exact @PortBatch.case314065084) (by exact @boundg2266) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2269 : Universal (edge g2269) 16 :=
  LeafCertificates.relabel g2269 g2240 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg2240) (by decide)

theorem boundg2270 : Universal (edge g2270) 20 :=
  combine_pieces g2270 g2271 g95 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 12 (by exact @boundg2271) (by exact @boundg95) (by decide) (by decide)

theorem boundg2281 : Universal (edge g2281) 13 :=
  combine_pieces g2281 g2282 g105 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    12 6 (by exact @boundg2282) (by exact @boundg105) (by decide) (by decide)

noncomputable def site314128340v8 : LeafCertificates.Entry :=
  ⟨"c16-314128340",PortBatch.entry314128340.tree,8,false,12,LeafCertificates.tail PortBatch.entry314128340.tree 8 false g2284 28 12
    (by exact @PortBatch.case314128340) (by exact @boundg2284) (by decide) {8,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314128340v9 : LeafCertificates.Entry :=
  ⟨"c16-314128340",PortBatch.entry314128340.tree,9,false,12,LeafCertificates.tail PortBatch.entry314128340.tree 9 false g2284 28 12
    (by exact @PortBatch.case314128340) (by exact @boundg2284) (by decide) {9,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2287 : Universal (edge g2287) 18 :=
  LeafCertificates.relabel g2287 g2260 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg2260) (by decide)

theorem boundg2291 : Universal (edge g2291) 12 :=
  LeafCertificates.relabel g2291 g2282 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg2282) (by decide)

theorem boundg2293 : Universal (edge g2293) 20 :=
  combine_pieces g2293 g2271 g1908 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 12 (by exact @boundg2271) (by exact @boundg1908) (by decide) (by decide)

theorem boundg2294 : Universal (edge g2294) 16 :=
  LeafCertificates.relabel g2294 g2111 ([5, 6, 11, 12, 13, 14, 9, 8, 10, 0, 1, 2, 3, 4, 7]).get true (by decide) (by decide) (by exact @boundg2111) (by decide)

def g2297p2 : Rule (edge g2297) :=
  labelled_rule g2297 g3 g2298 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg2298) (by decide) (by decide)

theorem boundg2300 : Universal (edge g2300) 18 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2300))).get ([a112] : List (PortOrder.Rule (edge g2300))).get 18 9 (by decide) (by decide) (by decide)

theorem boundg2303 : Universal (edge g2303) 14 :=
  combine_pieces g2303 g2225 g1914 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 8 (by exact @boundg2225) (by exact @boundg1914) (by decide) (by decide)

theorem boundg2317 : Universal (edge g2317) 19 :=
  ScoreSeed.by_scores ([g2317p0, g2317p1, g2317p2] : List (Rule (edge g2317))).get 19 8 9 (by decide) middle289

theorem boundg2324 : Universal (edge g2324) 15 :=
  LeafCertificates.relabel g2324 g2126 ([8, 2, 1, 3, 4, 5, 6, 7, 0, 10, 11, 12, 13, 9]).get false (by decide) (by decide) (by exact @boundg2126) (by decide)

def g2332p2 : Rule (edge g2332) :=
  labelled_rule g2332 g3 g2335 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg3) (by exact @boundg2335) (by decide) (by decide)

def g2337p1 : Rule (edge g2337) :=
  labelled_rule g2337 g2339 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg2339) (by exact @boundg3) (by decide) (by decide)

theorem boundg2344 : Universal (edge g2344) 15 :=
  combine_pieces g2344 g726 g2345 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 9 (by exact @boundg726) (by exact @boundg2345) (by decide) (by decide)

theorem boundg2350 : Universal (edge g2350) 10 :=
  combine_pieces g2350 g726 g92 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 4 (by exact @boundg726) (by exact @boundg92) (by decide) (by decide)

def g2351p1 : Rule (edge g2351) :=
  labelled_rule g2351 g2353 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg2353) (by exact @boundg3) (by decide) (by decide)

def g2355p5 : Rule (edge g2355) :=
  labelled_rule g2355 g2357 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg2357) (by exact @boundg3) (by decide) (by decide)

theorem boundg2360 : Universal (edge g2360) 8 :=
  by_window ([g2360p0, g2360p2] : List (Rule (edge g2360))).get 8 0 4 (by decide) (by decide)

theorem boundg2362 : Universal (edge g2362) 20 :=
  combine_pieces g2362 g2363 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    20 6 (by exact @boundg2363) (by exact @boundg101) (by decide) (by decide)

noncomputable def site318015378v2 : LeafCertificates.Entry :=
  ⟨"c16-318015378",PortBatch.entry318015378.tree,2,true,2,LeafCertificates.tail PortBatch.entry318015378.tree 2 true g2366 20 2
    (by exact @PortBatch.case318015378) (by exact @boundg2366) (by decide) {2,1,3,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2373 : Universal (edge g2373) 20 :=
  LeafCertificates.relabel g2373 g2366 ([0, 1, 6, 7, 8, 9, 10, 2, 3, 4, 5, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg2366) (by decide)

noncomputable def a114 : PortOrder.Rule (edge g2378) :=
  PortOrder.labelled g2378 (PortOrder.four 0 6 4 0) (PortOrder.four 0 8 4 0) (PortOrder.four 0 8 10 0)
    (PortOrder.forests g3 g1812 g69 g3) (PortOrder.four_bounds g3 g1812 g69 g3 (by exact @boundg3) (by exact @boundg1812) (by exact @boundg69) (by exact @boundg3))
    a114roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2378.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1812 g69 g3) p)) (a114roles e.1) (a114roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a116 : PortOrder.Rule (edge g2389) :=
  PortOrder.labelled g2389 (PortOrder.four 0 7 4 0) (PortOrder.four 0 8 4 0) (PortOrder.four 0 8 11 0)
    (PortOrder.forests g3 g158 g2058 g3) (PortOrder.four_bounds g3 g158 g2058 g3 (by exact @boundg3) (by exact @boundg158) (by exact @boundg2058) (by exact @boundg3))
    a116roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2389.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g158 g2058 g3) p)) (a116roles e.1) (a116roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2393 : Universal (edge g2393) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2393))).get ([a118] : List (PortOrder.Rule (edge g2393))).get 24 12 (by decide) (by decide) (by decide)

noncomputable def site320019028v1 : LeafCertificates.Entry :=
  ⟨"c16-320019028",PortBatch.entry320019028.tree,1,true,0,LeafCertificates.tail PortBatch.entry320019028.tree 1 true g2402 16 0
    (by exact @PortBatch.case320019028) (by exact @boundg2402) (by decide) {1,0,2,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2405 : Universal (edge g2405) 12 :=
  combine_pieces g2405 g96 g2058 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @boundg96) (by exact @boundg2058) (by decide) (by decide)

noncomputable def a119 : PortOrder.Rule (edge g2406) :=
  PortOrder.labelled g2406 (PortOrder.four 2 0 11 0) (PortOrder.four 2 0 12 0) (PortOrder.four 13 0 12 0)
    (PortOrder.forests g38 g3 g2407 g3) (PortOrder.four_bounds g38 g3 g2407 g3 (by exact @boundg38) (by exact @boundg3) (by exact @boundg2407) (by exact @boundg3))
    a119roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2406.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g38 g3 g2407 g3) p)) (a119roles e.1) (a119roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2408 : Universal (edge g2408) 12 :=
  LeafCertificates.relabel g2408 g2407 ([0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @boundg2407) (by decide)

theorem boundg2423 : Universal (edge g2423) 11 :=
  combine_pieces g2423 g1346 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    7 6 (by exact @boundg1346) (by exact @boundg11) (by decide) (by decide)

theorem boundg2427 : Universal (edge g2427) 22 :=
  LeafCertificates.relabel g2427 g1988 ([0, 4, 5, 6, 7, 8, 9, 10, 11, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg1988) (by decide)

noncomputable def a125 : PortOrder.Rule (edge g2431) :=
  PortOrder.labelled g2431 (PortOrder.four 0 2 9 0) (PortOrder.four 0 2 11 0) (PortOrder.four 0 11 11 0)
    (PortOrder.forests g3 g24 g2432 g3) (PortOrder.four_bounds g3 g24 g2432 g3 (by exact @boundg3) (by exact @boundg24) (by exact @boundg2432) (by exact @boundg3))
    a125roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2431.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g24 g2432 g3) p)) (a125roles e.1) (a125roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2433 : Universal (edge g2433) 28 :=
  by_window ([g2433p0] : List (Rule (edge g2433))).get 28 0 14 (by decide) (by decide)

noncomputable def a126 : PortOrder.Rule (edge g2438) :=
  PortOrder.labelled g2438 (PortOrder.four 0 4 7 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 11 8 0)
    (PortOrder.forests g3 g102 g2439 g3) (PortOrder.four_bounds g3 g102 g2439 g3 (by exact @boundg3) (by exact @boundg102) (by exact @boundg2439) (by exact @boundg3))
    a126roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2438.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g102 g2439 g3) p)) (a126roles e.1) (a126roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a129 : PortOrder.Rule (edge g2451) :=
  PortOrder.labelled g2451 (PortOrder.four 0 10 2 0) (PortOrder.four 0 12 2 0) (PortOrder.four 0 12 12 0)
    (PortOrder.forests g3 g2452 g24 g3) (PortOrder.four_bounds g3 g2452 g24 g3 (by exact @boundg3) (by exact @boundg2452) (by exact @boundg24) (by exact @boundg3))
    a129roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2451.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2452 g24 g3) p)) (a129roles e.1) (a129roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2456 : Universal (edge g2456) 16 :=
  LeafCertificates.relabel g2456 g2402 ([0, 8, 9, 10, 11, 12, 13, 14, 6, 5, 7, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @boundg2402) (by decide)

theorem boundg2462 : Universal (edge g2462) 15 :=
  LeafCertificates.relabel g2462 g2116 ([0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @boundg2116) (by decide)

theorem boundg2465 : Universal (edge g2465) 12 :=
  combine_pieces g2465 g2466 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2]).get
    12 3 (by exact @boundg2466) (by exact @boundg26) (by decide) (by decide)

noncomputable def site320113304v0 : LeafCertificates.Entry :=
  ⟨"c16-320113304",PortBatch.entry320113304.tree,0,true,0,LeafCertificates.tail PortBatch.entry320113304.tree 0 true g2478 16 0
    (by exact @PortBatch.case320113304) (by exact @boundg2478) (by decide) {0,1,9,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2482 : Universal (edge g2482) 13 :=
  LeafCertificates.relabel g2482 g2141 ([3, 2, 1, 0, 4, 5, 6, 8, 7, 9, 10]).get true (by decide) (by decide) (by exact @boundg2141) (by decide)

theorem boundg2485 : Universal (edge g2485) 11 :=
  LeafCertificates.relabel g2485 g2432 ([0, 5, 6, 7, 8, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @boundg2432) (by decide)

noncomputable def a134 : PortOrder.Rule (edge g2491) :=
  PortOrder.labelled g2491 (PortOrder.four 0 10 2 0) (PortOrder.four 0 12 2 0) (PortOrder.four 0 12 12 0)
    (PortOrder.forests g3 g2492 g24 g3) (PortOrder.four_bounds g3 g2492 g24 g3 (by exact @boundg3) (by exact @boundg2492) (by exact @boundg24) (by exact @boundg3))
    a134roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2491.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2492 g24 g3) p)) (a134roles e.1) (a134roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site320113308v0 : LeafCertificates.Entry :=
  ⟨"c16-320113308",PortBatch.entry320113308.tree,0,true,0,LeafCertificates.tail PortBatch.entry320113308.tree 0 true g2496 16 0
    (by exact @PortBatch.case320113308) (by exact @boundg2496) (by decide) {0,1,9,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2498 : Universal (edge g2498) 22 :=
  combine_pieces g2498 g2114 g52 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 4 (by exact @boundg2114) (by exact @boundg52) (by decide) (by decide)

theorem boundg2501 : Universal (edge g2501) 24 :=
  combine_pieces g2501 g2502 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2502) (by exact @boundg24) (by decide) (by decide)

theorem boundg2503 : Universal (edge g2503) 28 :=
  by_window ([g2503p1] : List (Rule (edge g2503))).get 28 0 14 (by decide) (by decide)

def g2505p1 : Rule (edge g2505) :=
  labelled_rule g2505 g3 g2508 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg2508) (by decide) (by decide)

theorem boundg2521 : Universal (edge g2521) 13 :=
  by_window ([g2521p5, g2521p2] : List (Rule (edge g2521))).get 13 2 5 (by decide) (by decide)

theorem boundg2523 : Universal (edge g2523) 8 :=
  by_window ([g2523p2, g2523p3] : List (Rule (edge g2523))).get 8 0 2 (by decide) (by decide)

theorem boundg2529 : Universal (edge g2529) 5 :=
  LeafCertificates.relabel g2529 g1077 ([3, 0, 1, 2, 4]).get false (by decide) (by decide) (by exact @boundg1077) (by decide)

def g2551p0 : Rule (edge g2551) :=
  labelled_rule g2551 g38 g975 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 7 (by exact @boundg38) (by exact @boundg975) (by decide) (by decide)

theorem boundg2557 : Universal (edge g2557) 5 :=
  LeafCertificates.relabel g2557 g1514 ([3, 4, 2, 1, 0]).get true (by decide) (by decide) (by exact @boundg1514) (by decide)

noncomputable def site326495930v1 : LeafCertificates.Entry :=
  ⟨"c16-326495930",PortBatch.entry326495930.tree,1,true,0,LeafCertificates.tail PortBatch.entry326495930.tree 1 true g2564 16 0
    (by exact @PortBatch.case326495930) (by exact @boundg2564) (by decide) {1,0,2,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2569 : Universal (edge g2569) 12 :=
  LeafCertificates.relabel g2569 g2452 ([0, 5, 6, 7, 8, 9, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @boundg2452) (by decide)

theorem boundg2571 : Universal (edge g2571) 22 :=
  combine_pieces g2571 g2572 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg2572) (by exact @boundg26) (by decide) (by decide)

noncomputable def site326495956v0 : LeafCertificates.Entry :=
  ⟨"c16-326495956",PortBatch.entry326495956.tree,0,false,0,LeafCertificates.tail PortBatch.entry326495956.tree 0 false g2580 16 0
    (by exact @PortBatch.case326495956) (by exact @boundg2580) (by decide) {0,1,9,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2581 : Universal (edge g2581) 16 :=
  LeafCertificates.relabel g2581 g2580 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2580) (by decide)

theorem boundg2584 : Universal (edge g2584) 14 :=
  combine_pieces g2584 g2585 g2192 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 6 (by exact @boundg2585) (by exact @boundg2192) (by decide) (by decide)

noncomputable def site326495960v1 : LeafCertificates.Entry :=
  ⟨"c16-326495960",PortBatch.entry326495960.tree,1,true,0,LeafCertificates.tail PortBatch.entry326495960.tree 1 true g2603 16 0
    (by exact @PortBatch.case326495960) (by exact @boundg2603) (by decide) {1,0,2,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2608 : Universal (edge g2608) 8 :=
  LeafCertificates.relabel g2608 g2439 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg2439) (by decide)

def g2610p0 : Rule (edge g2610) :=
  labelled_rule g2610 g3 g2611 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg2611) (by decide) (by decide)

theorem boundg2615 : Universal (edge g2615) 24 :=
  LeafCertificates.relabel g2615 g2120 ([1, 0, 6, 7, 8, 9, 10, 11, 12, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg2120) (by decide)

noncomputable def a140 : PortOrder.Rule (edge g2618) :=
  PortOrder.labelled g2618 (PortOrder.four 0 3 7 0) (PortOrder.four 0 3 7 0) (PortOrder.four 0 10 7 0)
    (PortOrder.forests g3 g26 g2619 g3) (PortOrder.four_bounds g3 g26 g2619 g3 (by exact @boundg3) (by exact @boundg26) (by exact @boundg2619) (by exact @boundg3))
    a140roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2618.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g26 g2619 g3) p)) (a140roles e.1) (a140roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2640 : Universal (edge g2640) 6 :=
  LeafCertificates.relabel g2640 g1993 ([2, 1, 3, 4, 0, 5]).get false (by decide) (by decide) (by exact @boundg1993) (by decide)

theorem boundg2648 : Universal (edge g2648) 16 :=
  combine_pieces g2648 g2639 g2649 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @boundg2639) (by exact @boundg2649) (by decide) (by decide)

theorem boundg2651 : Universal (edge g2651) 18 :=
  ScoreSeed.by_scores ([g2651p1, g2651p2] : List (Rule (edge g2651))).get 18 8 9 (by decide) (PortOrder.turn_middle (D:=edge g2651) (E:=edge g2652) (by decide) middle305 (by decide))

theorem boundg2668 : Universal (edge g2668) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2668))).get ([a143] : List (PortOrder.Rule (edge g2668))).get 28 14 (by decide) (by decide) (by decide)

def g2673p0 : Rule (edge g2673) :=
  labelled_rule g2673 g3 g2674 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg2674) (by decide) (by decide)

theorem boundg2679 : Universal (edge g2679) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2679))).get ([a144] : List (PortOrder.Rule (edge g2679))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg2694 : Universal (edge g2694) 15 :=
  LeafCertificates.relabel g2694 g1229 ([0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 8]).get false (by decide) (by decide) (by exact @boundg1229) (by decide)

theorem boundg2696 : Universal (edge g2696) 15 :=
  combine_pieces g2696 g2697 g2649 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    12 8 (by exact @boundg2697) (by exact @boundg2649) (by decide) (by decide)

def g2707p0 : Rule (edge g2707) :=
  labelled_rule g2707 g2708 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4]).get
    5 1 (by exact @boundg2708) (by exact @boundg13) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
