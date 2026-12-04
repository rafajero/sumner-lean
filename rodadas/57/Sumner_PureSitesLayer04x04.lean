import Sumner_LeafCertificates
import Sumner_PureSites03
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x03
import Sumner_PureSitesLayer01x05
import Sumner_PureSitesLayer01x07
import Sumner_PureSitesLayer01x10
import Sumner_PureSitesLayer01x11
import Sumner_PureSitesLayer01x12
import Sumner_PureSitesLayer01x13
import Sumner_PureSitesLayer01x15
import Sumner_PureSitesLayer01x16
import Sumner_PureSitesLayer01x17
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer02x05
import Sumner_PureSitesLayer03x02
import Sumner_PureSitesLayer03x03
import Sumner_PureSitesLayer03x04
import Sumner_PureSitesLayer03x05

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def a112 : PortOrder.Rule (edge g2300) :=
  PortOrder.labelled g2300 (PortOrder.four 0 6 2 0) (PortOrder.four 0 7 2 0) (PortOrder.four 0 7 8 0)
    (PortOrder.forests g3 g2118 g38 g3) (PortOrder.four_bounds g3 g2118 g38 g3 (by exact @boundg3) (by exact @boundg2118) (by exact @boundg38) (by exact @boundg3))
    a112roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2300.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2118 g38 g3) p)) (a112roles e.1) (a112roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g2317p0 : Rule (edge g2317) :=
  labelled_rule g2317 g13 g2318 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg13) (by exact @boundg2318) (by decide) (by decide)

def g2317p1 : Rule (edge g2317) :=
  labelled_rule g2317 g2320 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg2320) (by exact @boundg3) (by decide) (by decide)

def g2326p2 : Rule (edge g2326) :=
  labelled_rule g2326 g2328 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg2328) (by exact @boundg3) (by decide) (by decide)

def g2322p2 : Rule (edge g2322) :=
  labelled_rule g2322 g3 g2330 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @boundg3) (by exact @boundg2330) (by decide) (by decide)

theorem boundg2335 : Universal (edge g2335) 11 :=
  LeafCertificates.relabel g2335 g744 ([0, 1, 5, 6, 7, 8, 2, 3, 4, 9]).get false (by decide) (by decide) (by exact @boundg744) (by decide)

theorem boundg2339 : Universal (edge g2339) 11 :=
  combine_pieces g2339 g1926 g2340 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 6 (by exact @boundg1926) (by exact @boundg2340) (by decide) (by decide)

def g2337p2 : Rule (edge g2337) :=
  labelled_rule g2337 g3 g2341 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg2341) (by decide) (by decide)

def g2342p0 : Rule (edge g2342) :=
  labelled_rule g2342 g13 g2346 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0]).get
    1 15 (by exact @boundg13) (by exact @boundg2346) (by decide) (by decide)

def g2349p6 : Rule (edge g2349) :=
  labelled_rule g2349 g3 g959 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg959) (by decide) (by decide)

theorem boundg2353 : Universal (edge g2353) 15 :=
  combine_pieces g2353 g1268 g2345 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 9 (by exact @boundg1268) (by exact @boundg2345) (by decide) (by decide)

theorem boundg2357 : Universal (edge g2357) 9 :=
  combine_pieces g2357 g253 g2358 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 5 (by exact @boundg253) (by exact @boundg2358) (by decide) (by decide)

def g2360p0 : Rule (edge g2360) :=
  labelled_rule g2360 g3 g2361 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg2361) (by decide) (by decide)

theorem boundg2363 : Universal (edge g2363) 20 :=
  by_window ([g2363p1] : List (Rule (edge g2363))).get 20 10 0 (by decide) (by decide)

theorem boundg2366 : Universal (edge g2366) 20 :=
  combine_pieces g2366 g2367 g69 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 4 (by exact @boundg2367) (by exact @boundg69) (by decide) (by decide)

noncomputable def site320019001v1 : LeafCertificates.Entry :=
  ⟨"c16-320019001",PortBatch.entry320019001.tree,1,true,0,LeafCertificates.tail PortBatch.entry320019001.tree 1 true g2385 16 0
    (by exact @PortBatch.case320019001) (by exact @boundg2385) (by decide) {1,0,2,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def a118 : PortOrder.Rule (edge g2393) :=
  PortOrder.labelled g2393 (PortOrder.four 0 9 2 0) (PortOrder.four 0 11 2 0) (PortOrder.four 0 11 11 0)
    (PortOrder.forests g3 g1828 g24 g3) (PortOrder.four_bounds g3 g1828 g24 g3 (by exact @boundg3) (by exact @boundg1828) (by exact @boundg24) (by exact @boundg3))
    a118roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2393.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1828 g24 g3) p)) (a118roles e.1) (a118roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site320019028v0 : LeafCertificates.Entry :=
  ⟨"c16-320019028",PortBatch.entry320019028.tree,0,false,0,LeafCertificates.tail PortBatch.entry320019028.tree 0 false g2401 16 0
    (by exact @PortBatch.case320019028) (by exact @boundg2401) (by decide) {0,1,9,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2402 : Universal (edge g2402) 16 :=
  LeafCertificates.relabel g2402 g2401 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2401) (by decide)

theorem boundg2407 : Universal (edge g2407) 12 :=
  LeafCertificates.relabel g2407 g2071 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg2071) (by decide)

noncomputable def site320019029v1 : LeafCertificates.Entry :=
  ⟨"c16-320019029",PortBatch.entry320019029.tree,1,true,0,LeafCertificates.tail PortBatch.entry320019029.tree 1 true g2418 16 0
    (by exact @PortBatch.case320019029) (by exact @boundg2418) (by decide) {1,0,2,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2432 : Universal (edge g2432) 11 :=
  LeafCertificates.relabel g2432 g1755 ([0, 5, 6, 7, 8, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg1755) (by decide)

def g2433p0 : Rule (edge g2433) :=
  labelled_rule g2433 g3 g2434 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg2434) (by decide) (by decide)

noncomputable def site320113264v1 : LeafCertificates.Entry :=
  ⟨"c16-320113264",PortBatch.entry320113264.tree,1,false,0,LeafCertificates.tail PortBatch.entry320113264.tree 1 false g2436 16 0
    (by exact @PortBatch.case320113264) (by exact @boundg2436) (by decide) {1,0,2,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2439 : Universal (edge g2439) 8 :=
  LeafCertificates.relabel g2439 g2054 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @boundg2054) (by decide)

theorem boundg2452 : Universal (edge g2452) 12 :=
  combine_pieces g2452 g2105 g101 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 6 (by exact @boundg2105) (by exact @boundg101) (by decide) (by decide)

noncomputable def site320113264v12 : LeafCertificates.Entry :=
  ⟨"c16-320113264",PortBatch.entry320113264.tree,12,false,3,LeafCertificates.tail PortBatch.entry320113264.tree 12 false g2454 22 3
    (by exact @PortBatch.case320113264) (by exact @boundg2454) (by decide) {12,0,13,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113268v1 : LeafCertificates.Entry :=
  ⟨"c16-320113268",PortBatch.entry320113268.tree,1,false,0,LeafCertificates.tail PortBatch.entry320113268.tree 1 false g2457 16 0
    (by exact @PortBatch.case320113268) (by exact @boundg2457) (by decide) {1,0,2,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2466 : Universal (edge g2466) 12 :=
  by_window ([g2466p3, g2466p2] : List (Rule (edge g2466))).get 12 5 0 (by decide) (by decide)

theorem boundg2478 : Universal (edge g2478) 16 :=
  LeafCertificates.relabel g2478 g2385 ([8, 0, 12, 13, 14, 9, 10, 11, 6, 5, 7, 2, 1, 3, 4]).get true (by decide) (by decide) (by exact @boundg2385) (by decide)

theorem boundg2492 : Universal (edge g2492) 12 :=
  combine_pieces g2492 g2105 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 6 (by exact @boundg2105) (by exact @boundg11) (by decide) (by decide)

noncomputable def site320113304v12 : LeafCertificates.Entry :=
  ⟨"c16-320113304",PortBatch.entry320113304.tree,12,false,3,LeafCertificates.tail PortBatch.entry320113304.tree 12 false g2494 22 3
    (by exact @PortBatch.case320113304) (by exact @boundg2494) (by decide) {12,0,13,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2496 : Universal (edge g2496) 16 :=
  LeafCertificates.relabel g2496 g2418 ([0, 8, 9, 10, 11, 12, 13, 14, 6, 5, 7, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @boundg2418) (by decide)

def g2499p1 : Rule (edge g2499) :=
  labelled_rule g2499 g3 g2500 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg2500) (by decide) (by decide)

theorem boundg2502 : Universal (edge g2502) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2502))).get ([a136] : List (PortOrder.Rule (edge g2502))).get 24 12 (by decide) (by decide) (by decide)

def g2503p1 : Rule (edge g2503) :=
  labelled_rule g2503 g3 g2504 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg2504) (by decide) (by decide)

theorem boundg2508 : Universal (edge g2508) 15 :=
  combine_pieces g2508 g2127 g158 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @boundg2127) (by exact @boundg158) (by decide) (by decide)

def g2521p5 : Rule (edge g2521) :=
  labelled_rule g2521 g2522 g2358 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 5 (by exact @boundg2522) (by exact @boundg2358) (by decide) (by decide)

def g2523p3 : Rule (edge g2523) :=
  labelled_rule g2523 g3 g2358 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg2358) (by decide) (by decide)

def g2525p11 : Rule (edge g2525) :=
  labelled_rule g2525 g3 g2526 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg2526) (by decide) (by decide)

def g2531p6 : Rule (edge g2531) :=
  labelled_rule g2531 g3 g2534 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg2534) (by decide) (by decide)

def g2540p2 : Rule (edge g2540) :=
  labelled_rule g2540 g2522 g2541 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @boundg2522) (by exact @boundg2541) (by decide) (by decide)

def g2545p5 : Rule (edge g2545) :=
  labelled_rule g2545 g2522 g745 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5)]).get
    4 7 (by exact @boundg2522) (by exact @boundg745) (by decide) (by decide)

def g2556p7 : Rule (edge g2556) :=
  labelled_rule g2556 g3 g2558 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg2558) (by decide) (by decide)

noncomputable def site326495930v0 : LeafCertificates.Entry :=
  ⟨"c16-326495930",PortBatch.entry326495930.tree,0,false,0,LeafCertificates.tail PortBatch.entry326495930.tree 0 false g2563 16 0
    (by exact @PortBatch.case326495930) (by exact @boundg2563) (by decide) {0,1,9,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2564 : Universal (edge g2564) 16 :=
  LeafCertificates.relabel g2564 g2563 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2563) (by decide)

theorem boundg2572 : Universal (edge g2572) 22 :=
  by_window ([g2572p0] : List (Rule (edge g2572))).get 22 0 11 (by decide) (by decide)

theorem boundg2580 : Universal (edge g2580) 16 :=
  LeafCertificates.relabel g2580 g2457 ([0, 8, 9, 10, 11, 12, 13, 14, 6, 5, 7, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @boundg2457) (by decide)

def g2593p2 : Rule (edge g2593) :=
  labelled_rule g2593 g38 g2595 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @boundg38) (by exact @boundg2595) (by decide) (by decide)

theorem boundg2603 : Universal (edge g2603) 16 :=
  LeafCertificates.relabel g2603 g2436 ([0, 6, 5, 7, 2, 1, 3, 4, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg2436) (by decide)

theorem boundg2611 : Universal (edge g2611) 11 :=
  combine_pieces g2611 g593 g2612 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 7 (by exact @boundg593) (by exact @boundg2612) (by decide) (by decide)

theorem boundg2619 : Universal (edge g2619) 7 :=
  LeafCertificates.relabel g2619 g2037 ([3, 5, 4, 6, 0, 1, 2]).get false (by decide) (by decide) (by exact @boundg2037) (by decide)

def g2636p0 : Rule (edge g2636) :=
  labelled_rule g2636 g24 g2641 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1]).get
    2 15 (by exact @boundg24) (by exact @boundg2641) (by decide) (by decide)

def g2636p2 : Rule (edge g2636) :=
  labelled_rule g2636 g3 g2643 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg3) (by exact @boundg2643) (by decide) (by decide)

def g2645p2 : Rule (edge g2645) :=
  labelled_rule g2645 g3 g2646 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg2646) (by decide) (by decide)

theorem boundg2649 : Universal (edge g2649) 8 :=
  LeafCertificates.relabel g2649 g1914 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg1914) (by decide)

def g2651p1 : Rule (edge g2651) :=
  labelled_rule g2651 g2653 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg2653) (by exact @boundg3) (by decide) (by decide)

def g2656p1 : Rule (edge g2656) :=
  labelled_rule g2656 g2657 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg2657) (by exact @boundg3) (by decide) (by decide)

def g2661p4 : Rule (edge g2661) :=
  labelled_rule g2661 g2662 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg2662) (by exact @boundg3) (by decide) (by decide)

def g2656p0 : Rule (edge g2656) :=
  labelled_rule g2656 g24 g2666 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1]).get
    2 14 (by exact @boundg24) (by exact @boundg2666) (by decide) (by decide)

noncomputable def a143 : PortOrder.Rule (edge g2668) :=
  PortOrder.labelled g2668 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g3 g6 g2669 g3) (PortOrder.four_bounds g3 g6 g2669 g3 (by exact @boundg3) (by exact @boundg6) (by exact @boundg2669) (by exact @boundg3))
    a143roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2668.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g6 g2669 g3) p)) (a143roles e.1) (a143roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site329254946v1 : LeafCertificates.Entry :=
  ⟨"c16-329254946",PortBatch.entry329254946.tree,1,true,0,LeafCertificates.tail PortBatch.entry329254946.tree 1 true g2671 16 0
    (by exact @PortBatch.case329254946) (by exact @boundg2671) (by decide) {1,0,2,7,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2674 : Universal (edge g2674) 10 :=
  combine_pieces g2674 g87 g2675 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    8 5 (by exact @boundg87) (by exact @boundg2675) (by decide) (by decide)

noncomputable def a144 : PortOrder.Rule (edge g2679) :=
  PortOrder.labelled g2679 (PortOrder.four 0 9 4 0) (PortOrder.four 0 12 4 0) (PortOrder.four 0 12 13 0)
    (PortOrder.forests g3 g2680 g6 g3) (PortOrder.four_bounds g3 g2680 g6 g3 (by exact @boundg3) (by exact @boundg2680) (by exact @boundg6) (by exact @boundg3))
    a144roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2679.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2680 g6 g3) p)) (a144roles e.1) (a144roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site329254970v10 : LeafCertificates.Entry :=
  ⟨"c16-329254970",PortBatch.entry329254970.tree,10,false,8,LeafCertificates.tail PortBatch.entry329254970.tree 10 false g2687 24 8
    (by exact @PortBatch.case329254970) (by exact @boundg2687) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254970v11 : LeafCertificates.Entry :=
  ⟨"c16-329254970",PortBatch.entry329254970.tree,11,false,8,LeafCertificates.tail PortBatch.entry329254970.tree 11 false g2687 24 8
    (by exact @PortBatch.case329254970) (by exact @boundg2687) (by decide) {11,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254970v12 : LeafCertificates.Entry :=
  ⟨"c16-329254970",PortBatch.entry329254970.tree,12,false,8,LeafCertificates.tail PortBatch.entry329254970.tree 12 false g2687 24 8
    (by exact @PortBatch.case329254970) (by exact @boundg2687) (by decide) {12,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254970v13 : LeafCertificates.Entry :=
  ⟨"c16-329254970",PortBatch.entry329254970.tree,13,false,8,LeafCertificates.tail PortBatch.entry329254970.tree 13 false g2687 24 8
    (by exact @PortBatch.case329254970) (by exact @boundg2687) (by decide) {13,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254970v14 : LeafCertificates.Entry :=
  ⟨"c16-329254970",PortBatch.entry329254970.tree,14,true,8,LeafCertificates.tail PortBatch.entry329254970.tree 14 true g2688 24 8
    (by exact @PortBatch.case329254970) (by exact @boundg2688) (by decide) {14,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254970v15 : LeafCertificates.Entry :=
  ⟨"c16-329254970",PortBatch.entry329254970.tree,15,true,8,LeafCertificates.tail PortBatch.entry329254970.tree 15 true g2688 24 8
    (by exact @PortBatch.case329254970) (by exact @boundg2688) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2691p2 : Rule (edge g2691) :=
  labelled_rule g2691 g2692 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg2692) (by exact @boundg3) (by decide) (by decide)

def g2702p0 : Rule (edge g2702) :=
  labelled_rule g2702 g2704 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6]).get
    8 1 (by exact @boundg2704) (by exact @boundg13) (by decide) (by decide)

theorem boundg2708 : Universal (edge g2708) 5 :=
  LeafCertificates.relabel g2708 g2675 ([3, 0, 1, 2, 4]).get true (by decide) (by decide) (by exact @boundg2675) (by decide)

def g2707p3 : Rule (edge g2707) :=
  labelled_rule g2707 g2709 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg2709) (by exact @boundg3) (by decide) (by decide)

noncomputable def site329255004v9 : LeafCertificates.Entry :=
  ⟨"c16-329255004",PortBatch.entry329255004.tree,9,false,0,LeafCertificates.tail PortBatch.entry329255004.tree 9 false g2710 17 0
    (by exact @PortBatch.case329255004) (by exact @boundg2710) (by decide) {9,0,10,11,12,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329255004v10 : LeafCertificates.Entry :=
  ⟨"c16-329255004",PortBatch.entry329255004.tree,10,true,9,LeafCertificates.tail PortBatch.entry329255004.tree 10 true g2711 25 9
    (by exact @PortBatch.case329255004) (by exact @boundg2711) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329255004v11 : LeafCertificates.Entry :=
  ⟨"c16-329255004",PortBatch.entry329255004.tree,11,true,9,LeafCertificates.tail PortBatch.entry329255004.tree 11 true g2711 25 9
    (by exact @PortBatch.case329255004) (by exact @boundg2711) (by decide) {11,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329255004v12 : LeafCertificates.Entry :=
  ⟨"c16-329255004",PortBatch.entry329255004.tree,12,true,9,LeafCertificates.tail PortBatch.entry329255004.tree 12 true g2711 25 9
    (by exact @PortBatch.case329255004) (by exact @boundg2711) (by decide) {12,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329255004v13 : LeafCertificates.Entry :=
  ⟨"c16-329255004",PortBatch.entry329255004.tree,13,true,9,LeafCertificates.tail PortBatch.entry329255004.tree 13 true g2711 25 9
    (by exact @PortBatch.case329255004) (by exact @boundg2711) (by decide) {13,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
