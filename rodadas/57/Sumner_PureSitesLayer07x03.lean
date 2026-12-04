import Sumner_LeafCertificates
import Sumner_PureSites02
import Sumner_PureSitesLayer01x08
import Sumner_PureSitesLayer01x09
import Sumner_PureSitesLayer01x13
import Sumner_PureSitesLayer01x14
import Sumner_PureSitesLayer01x15
import Sumner_PureSitesLayer01x16
import Sumner_PureSitesLayer01x17
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer02x05
import Sumner_PureSitesLayer03x04
import Sumner_PureSitesLayer04x04
import Sumner_PureSitesLayer05x03
import Sumner_PureSitesLayer06x02
import Sumner_PureSitesLayer06x03

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg2386 : Universal (edge g2386) 22 :=
  combine_pieces g2386 g2387 g92 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 4 (by exact @boundg2387) (by exact @boundg92) (by decide) (by decide)

theorem boundg2388 : Universal (edge g2388) 24 :=
  combine_pieces g2388 g2389 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2389) (by exact @boundg24) (by decide) (by decide)

theorem boundg2391 : Universal (edge g2391) 13 :=
  LeafCertificates.relabel g2391 g2176 ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @boundg2176) (by decide)

noncomputable def site320019001v6 : LeafCertificates.Entry :=
  ⟨"c16-320019001",PortBatch.entry320019001.tree,6,false,6,LeafCertificates.tail PortBatch.entry320019001.tree 6 false g2392 24 6
    (by exact @PortBatch.case320019001) (by exact @boundg2392) (by decide) {6,1,7,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2394p1 : Rule (edge g2394) :=
  labelled_rule g2394 g2395 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg2395) (by exact @boundg3) (by decide) (by decide)

theorem boundg2399 : Universal (edge g2399) 24 :=
  LeafCertificates.relabel g2399 g2392 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2392) (by decide)

theorem boundg2404 : Universal (edge g2404) 24 :=
  by_window ([g2404p1] : List (Rule (edge g2404))).get 24 12 0 (by decide) (by decide)

theorem boundg2406 : Universal (edge g2406) 27 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2406))).get ([a119, a120] : List (PortOrder.Rule (edge g2406))).get 27 13 (by decide) (by decide) (by decide)

theorem boundg2410 : Universal (edge g2410) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2410))).get ([a121] : List (PortOrder.Rule (edge g2410))).get 24 12 (by decide) (by decide) (by decide)

def g2411p1 : Rule (edge g2411) :=
  labelled_rule g2411 g2412 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg2412) (by exact @boundg3) (by decide) (by decide)

theorem boundg2422 : Universal (edge g2422) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2422))).get ([a123] : List (PortOrder.Rule (edge g2422))).get 24 12 (by decide) (by decide) (by decide)

theorem boundg2425 : Universal (edge g2425) 14 :=
  LeafCertificates.relabel g2425 g2395 ([7, 1, 2, 3, 4, 6, 5, 0, 11, 12, 13, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg2395) (by decide)

noncomputable def site320019029v9 : LeafCertificates.Entry :=
  ⟨"c16-320019029",PortBatch.entry320019029.tree,9,true,5,LeafCertificates.tail PortBatch.entry320019029.tree 9 true g2426 22 5
    (by exact @PortBatch.case320019029) (by exact @boundg2426) (by decide) {9,0,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def a124 : PortOrder.Rule (edge g2428) :=
  PortOrder.labelled g2428 (PortOrder.four 0 11 2 0) (PortOrder.four 0 12 2 0) (PortOrder.four 0 12 13 0)
    (PortOrder.forests g3 g2429 g38 g3) (PortOrder.four_bounds g3 g2429 g38 g3 (by exact @boundg3) (by exact @boundg2429) (by exact @boundg38) (by exact @boundg3))
    a124roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2428.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2429 g38 g3) p)) (a124roles e.1) (a124roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2430 : Universal (edge g2430) 24 :=
  combine_pieces g2430 g2431 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    24 2 (by exact @boundg2431) (by exact @boundg24) (by decide) (by decide)

theorem boundg2437 : Universal (edge g2437) 24 :=
  combine_pieces g2437 g2438 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2438) (by exact @boundg24) (by decide) (by decide)

noncomputable def a128 : PortOrder.Rule (edge g2444) :=
  PortOrder.labelled g2444 (PortOrder.four 0 2 9 0) (PortOrder.four 0 2 11 0) (PortOrder.four 0 11 11 0)
    (PortOrder.forests g3 g45 g2445 g3) (PortOrder.four_bounds g3 g45 g2445 g3 (by exact @boundg3) (by exact @boundg45) (by exact @boundg2445) (by exact @boundg3))
    a128roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2444.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g45 g2445 g3) p)) (a128roles e.1) (a128roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2447 : Universal (edge g2447) 14 :=
  LeafCertificates.relabel g2447 g2166 ([3, 8, 9, 10, 11, 13, 12, 2, 1, 0, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg2166) (by decide)

theorem boundg2449 : Universal (edge g2449) 24 :=
  LeafCertificates.relabel g2449 g2074 ([1, 0, 6, 7, 8, 9, 10, 11, 12, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg2074) (by decide)

theorem boundg2450 : Universal (edge g2450) 26 :=
  combine_pieces g2450 g2451 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inl 10, .inl 11, .inl 12, .inl 13]).get
    26 1 (by exact @boundg2451) (by exact @boundg13) (by decide) (by decide)

noncomputable def a130 : PortOrder.Rule (edge g2459) :=
  PortOrder.labelled g2459 (PortOrder.four 0 4 7 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 11 8 0)
    (PortOrder.forests g3 g102 g2460 g3) (PortOrder.four_bounds g3 g102 g2460 g3 (by exact @boundg3) (by exact @boundg102) (by exact @boundg2460) (by exact @boundg3))
    a130roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2459.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g102 g2460 g3) p)) (a130roles e.1) (a130roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2464 : Universal (edge g2464) 24 :=
  by_window ([g2464p9] : List (Rule (edge g2464))).get 24 0 12 (by decide) (by decide)

def g2468p1 : Rule (edge g2468) :=
  labelled_rule g2468 g3 g2469 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg2469) (by decide) (by decide)

theorem boundg2472 : Universal (edge g2472) 14 :=
  LeafCertificates.relabel g2472 g2412 ([0, 7, 8, 9, 10, 11, 12, 13, 6, 5, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @boundg2412) (by decide)

def g2470p1 : Rule (edge g2470) :=
  labelled_rule g2470 g3 g2473 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg2473) (by decide) (by decide)

theorem boundg2476 : Universal (edge g2476) 11 :=
  LeafCertificates.relabel g2476 g2130 ([0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @boundg2130) (by decide)

noncomputable def site320113304v2 : LeafCertificates.Entry :=
  ⟨"c16-320113304",PortBatch.entry320113304.tree,2,true,5,LeafCertificates.tail PortBatch.entry320113304.tree 2 true g2480 22 5
    (by exact @PortBatch.case320113304) (by exact @boundg2480) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2481 : Universal (edge g2481) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2481))).get ([a132] : List (PortOrder.Rule (edge g2481))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg2484 : Universal (edge g2484) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2484))).get ([a133] : List (PortOrder.Rule (edge g2484))).get 24 12 (by decide) (by decide) (by decide)

theorem boundg2489 : Universal (edge g2489) 24 :=
  LeafCertificates.relabel g2489 g2046 ([1, 0, 6, 7, 8, 9, 10, 11, 12, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg2046) (by decide)

theorem boundg2490 : Universal (edge g2490) 26 :=
  combine_pieces g2490 g2491 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inl 10, .inl 11, .inl 12, .inl 13]).get
    26 1 (by exact @boundg2491) (by exact @boundg13) (by decide) (by decide)

theorem boundg2499 : Universal (edge g2499) 28 :=
  PortOrder.by_crossing ([g2499p1] : List (Rule (edge g2499))).get ([a135] : List (PortOrder.Rule (edge g2499))).get 28 14 (by decide) (by decide) (by decide)

def g2510p1 : Rule (edge g2510) :=
  labelled_rule g2510 g3 g2511 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg2511) (by decide) (by decide)

theorem boundg2516 : Universal (edge g2516) 16 :=
  combine_pieces g2516 g1402 g2517 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 11 (by exact @boundg1402) (by exact @boundg2517) (by decide) (by decide)

theorem boundg2519 : Universal (edge g2519) 16 :=
  by_window ([g2519p2, g2519p3, g2519p6] : List (Rule (edge g2519))).get 16 0 8 (by decide) (by decide)

theorem boundg2532 : Universal (edge g2532) 4 :=
  LeafCertificates.relabel g2532 g1510 ([2, 3, 1, 0]).get true (by decide) (by decide) (by exact @boundg1510) (by decide)

theorem boundg2543 : Universal (edge g2543) 8 :=
  by_window ([g2543p0, g2543p2] : List (Rule (edge g2543))).get 8 1 3 (by decide) (by decide)

theorem boundg2545 : Universal (edge g2545) 14 :=
  by_window ([g2545p5, g2545p2, g2545p0, g2545p10] : List (Rule (edge g2545))).get 14 0 7 (by decide) (by decide)

def g2553p10 : Rule (edge g2553) :=
  labelled_rule g2553 g3 g2554 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg2554) (by decide) (by decide)

theorem boundg2556 : Universal (edge g2556) 13 :=
  by_window ([g2556p2, g2556p7] : List (Rule (edge g2556))).get 13 0 5 (by decide) (by decide)

def g2560p6 : Rule (edge g2560) :=
  labelled_rule g2560 g3 g2561 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg2561) (by decide) (by decide)

theorem boundg2568 : Universal (edge g2568) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2568))).get ([a137] : List (PortOrder.Rule (edge g2568))).get 26 13 (by decide) (by decide) (by decide)

noncomputable def site326495930v12 : LeafCertificates.Entry :=
  ⟨"c16-326495930",PortBatch.entry326495930.tree,12,true,3,LeafCertificates.tail PortBatch.entry326495930.tree 12 true g2578 22 3
    (by exact @PortBatch.case326495930) (by exact @boundg2578) (by decide) {12,0,13,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2583 : Universal (edge g2583) 26 :=
  PortOrder.by_crossing ([g2583p1] : List (Rule (edge g2583))).get ([a138] : List (PortOrder.Rule (edge g2583))).get 26 13 (by decide) (by decide) (by decide)

theorem boundg2588 : Universal (edge g2588) 14 :=
  LeafCertificates.relabel g2588 g2469 ([0, 6, 5, 2, 1, 3, 4, 7, 8, 9, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg2469) (by decide)

theorem boundg2589 : Universal (edge g2589) 15 :=
  LeafCertificates.relabel g2589 g2473 ([0, 8, 9, 10, 11, 12, 13, 6, 5, 7, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @boundg2473) (by decide)

def g2593p0 : Rule (edge g2593) :=
  labelled_rule g2593 g3 g2594 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg2594) (by decide) (by decide)

def g2604p0 : Rule (edge g2604) :=
  labelled_rule g2604 g3 g2607 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg2607) (by decide) (by decide)

theorem boundg2609 : Universal (edge g2609) 22 :=
  combine_pieces g2609 g2610 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg2610) (by exact @boundg26) (by decide) (by decide)

noncomputable def site326495960v9 : LeafCertificates.Entry :=
  ⟨"c16-326495960",PortBatch.entry326495960.tree,9,true,7,LeafCertificates.tail PortBatch.entry326495960.tree 9 true g2614 24 7
    (by exact @PortBatch.case326495960) (by exact @boundg2614) (by decide) {9,0,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2617 : Universal (edge g2617) 21 :=
  combine_pieces g2617 g2618 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    21 3 (by exact @boundg2618) (by exact @boundg26) (by decide) (by decide)

noncomputable def site327143148v0 : LeafCertificates.Entry :=
  ⟨"c16-327143148",PortBatch.entry327143148.tree,0,false,0,LeafCertificates.tail PortBatch.entry327143148.tree 0 false g2622 16 0
    (by exact @PortBatch.case327143148) (by exact @boundg2622) (by decide) {0,1,9,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2623 : Universal (edge g2623) 16 :=
  LeafCertificates.relabel g2623 g2622 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2622) (by decide)

theorem boundg2628 : Universal (edge g2628) 24 :=
  LeafCertificates.relabel g2628 g2100 ([1, 0, 9, 10, 11, 12, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg2100) (by decide)

def g2636p1 : Rule (edge g2636) :=
  labelled_rule g2636 g2638 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg2638) (by exact @boundg3) (by decide) (by decide)

theorem boundg2645 : Universal (edge g2645) 27 :=
  ScoreSeed.by_scores ([g2645p2, g2645p1] : List (Rule (edge g2645))).get 27 11 14 (by decide) middle304

noncomputable def site329254634v9 : LeafCertificates.Entry :=
  ⟨"c16-329254634",PortBatch.entry329254634.tree,9,true,0,LeafCertificates.tail PortBatch.entry329254634.tree 9 true g2650 18 0
    (by exact @PortBatch.case329254634) (by exact @boundg2650) (by decide) {9,0,10,11,12,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2664 : Universal (edge g2664) 8 :=
  LeafCertificates.relabel g2664 g2460 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg2460) (by decide)

theorem boundg2672 : Universal (edge g2672) 20 :=
  combine_pieces g2672 g2673 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 4 (by exact @boundg2673) (by exact @boundg6) (by decide) (by decide)

def g2676p1 : Rule (edge g2676) :=
  labelled_rule g2676 g2677 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg2677) (by exact @boundg3) (by decide) (by decide)

noncomputable def site329254946v14 : LeafCertificates.Entry :=
  ⟨"c16-329254946",PortBatch.entry329254946.tree,14,true,12,LeafCertificates.tail PortBatch.entry329254946.tree 14 true g2684 28 12
    (by exact @PortBatch.case329254946) (by exact @boundg2684) (by decide) {14,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254946v15 : LeafCertificates.Entry :=
  ⟨"c16-329254946",PortBatch.entry329254946.tree,15,true,12,LeafCertificates.tail PortBatch.entry329254946.tree 15 true g2684 28 12
    (by exact @PortBatch.case329254946) (by exact @boundg2684) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2691 : Universal (edge g2691) 26 :=
  ScoreSeed.by_scores ([g2691p2, g2691p8] : List (Rule (edge g2691))).get 26 11 14 (by decide) middle308

def g2705p0 : Rule (edge g2705) :=
  labelled_rule g2705 g2706 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5]).get
    6 1 (by exact @boundg2706) (by exact @boundg13) (by decide) (by decide)

def g2705p3 : Rule (edge g2705) :=
  labelled_rule g2705 g2707 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 0 (by exact @boundg2707) (by exact @boundg3) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
