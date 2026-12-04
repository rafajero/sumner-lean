import Sumner_LeafCertificates
import Sumner_PureSites04
import Sumner_PureSitesLayer01x01
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x03
import Sumner_PureSitesLayer02x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def site028385212v2 : LeafCertificates.Entry :=
  ⟨"c16-028385212",PortBatch.entry028385212.tree,2,false,0,LeafCertificates.tail PortBatch.entry028385212.tree 2 false g400 15 0
    (by exact @PortBatch.case028385212) (by exact @boundg400) (by decide) {2,1,3,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385212v3 : LeafCertificates.Entry :=
  ⟨"c16-028385212",PortBatch.entry028385212.tree,3,true,8,LeafCertificates.tail PortBatch.entry028385212.tree 3 true g401 24 8
    (by exact @PortBatch.case028385212) (by exact @boundg401) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385212v4 : LeafCertificates.Entry :=
  ⟨"c16-028385212",PortBatch.entry028385212.tree,4,true,8,LeafCertificates.tail PortBatch.entry028385212.tree 4 true g401 24 8
    (by exact @PortBatch.case028385212) (by exact @boundg401) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385212v5 : LeafCertificates.Entry :=
  ⟨"c16-028385212",PortBatch.entry028385212.tree,5,true,8,LeafCertificates.tail PortBatch.entry028385212.tree 5 true g401 24 8
    (by exact @PortBatch.case028385212) (by exact @boundg401) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385212v6 : LeafCertificates.Entry :=
  ⟨"c16-028385212",PortBatch.entry028385212.tree,6,true,8,LeafCertificates.tail PortBatch.entry028385212.tree 6 true g401 24 8
    (by exact @PortBatch.case028385212) (by exact @boundg401) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg404 : Universal (edge g404) 14 :=
  combine_pieces g404 g405 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 4 (by exact @boundg405) (by exact @boundg6) (by decide) (by decide)

theorem boundg406 : Universal (edge g406) 15 :=
  combine_pieces g406 g210 g407 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7]).get
    13 7 (by exact @boundg210) (by exact @boundg407) (by decide) (by decide)

theorem boundg408 : Universal (edge g408) 17 :=
  combine_pieces g408 g409 g216 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 8 (by exact @boundg409) (by exact @boundg216) (by decide) (by decide)

theorem boundg413 : Universal (edge g413) 8 :=
  combine_pieces g413 g414 g38 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg414) (by exact @boundg38) (by decide) (by decide)

def g412p4 : Rule (edge g412) :=
  labelled_rule g412 g26 g415 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5)]).get
    3 7 (by exact @boundg26) (by exact @boundg415) (by decide) (by decide)

def g412p5 : Rule (edge g412) :=
  labelled_rule g412 g3 g416 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg416) (by decide) (by decide)

theorem boundg417 : Universal (edge g417) 15 :=
  combine_pieces g417 g216 g418 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    8 10 (by exact @boundg216) (by exact @boundg418) (by decide) (by decide)

theorem boundg421 : Universal (edge g421) 14 :=
  combine_pieces g421 g418 g253 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 6 (by exact @boundg418) (by exact @boundg253) (by decide) (by decide)

theorem boundg423 : Universal (edge g423) 12 :=
  combine_pieces g423 g418 g52 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 4 (by exact @boundg418) (by exact @boundg52) (by decide) (by decide)

theorem boundg424 : Universal (edge g424) 13 :=
  combine_pieces g424 g314 g414 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    7 8 (by exact @boundg314) (by exact @boundg414) (by decide) (by decide)

theorem boundg427 : Universal (edge g427) 10 :=
  combine_pieces g427 g414 g235 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg414) (by exact @boundg235) (by decide) (by decide)

theorem boundg428 : Universal (edge g428) 10 :=
  combine_pieces g428 g418 g38 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @boundg418) (by exact @boundg38) (by decide) (by decide)

theorem boundg431 : Universal (edge g431) 9 :=
  combine_pieces g431 g414 g240 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg414) (by exact @boundg240) (by decide) (by decide)

def g430p5 : Rule (edge g430) :=
  labelled_rule g430 g26 g432 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6)]).get
    3 8 (by exact @boundg26) (by exact @boundg432) (by decide) (by decide)

def g422p7 : Rule (edge g422) :=
  labelled_rule g422 g26 g433 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @boundg26) (by exact @boundg433) (by decide) (by decide)

theorem boundg435 : Universal (edge g435) 14 :=
  combine_pieces g435 g436 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 4 (by exact @boundg436) (by exact @boundg6) (by decide) (by decide)

def g434p8 : Rule (edge g434) :=
  labelled_rule g434 g437 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg437) (by exact @boundg3) (by decide) (by decide)

theorem boundg440 : Universal (edge g440) 14 :=
  combine_pieces g440 g441 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 4 (by exact @boundg441) (by exact @boundg6) (by decide) (by decide)

theorem boundg442 : Universal (edge g442) 15 :=
  combine_pieces g442 g299 g407 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    13 7 (by exact @boundg299) (by exact @boundg407) (by decide) (by decide)

theorem boundg445 : Universal (edge g445) 13 :=
  combine_pieces g445 g441 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 3 (by exact @boundg441) (by exact @boundg26) (by decide) (by decide)

def g447p2 : Rule (edge g447) :=
  labelled_rule g447 g26 g448 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3)]).get
    3 4 (by exact @boundg26) (by exact @boundg448) (by decide) (by decide)

def g447p1 : Rule (edge g447) :=
  labelled_rule g447 g449 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0)]).get
    7 1 (by exact @boundg449) (by exact @boundg13) (by decide) (by decide)

theorem boundg451 : Universal (edge g451) 12 :=
  combine_pieces g451 g441 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 2 (by exact @boundg441) (by exact @boundg24) (by decide) (by decide)

def g453p0 : Rule (edge g453) :=
  labelled_rule g453 g3 g454 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg454) (by decide) (by decide)

def g453p6 : Rule (edge g453) :=
  labelled_rule g453 g26 g455 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inr (.inl 7)]).get
    3 9 (by exact @boundg26) (by exact @boundg455) (by decide) (by decide)

def g450p7 : Rule (edge g450) :=
  labelled_rule g450 g26 g456 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8)]).get
    3 11 (by exact @boundg26) (by exact @boundg456) (by decide) (by decide)

noncomputable def site028385220v3 : LeafCertificates.Entry :=
  ⟨"c16-028385220",PortBatch.entry028385220.tree,3,true,7,LeafCertificates.tail PortBatch.entry028385220.tree 3 true g457 23 7
    (by exact @PortBatch.case028385220) (by exact @boundg457) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385220v4 : LeafCertificates.Entry :=
  ⟨"c16-028385220",PortBatch.entry028385220.tree,4,true,7,LeafCertificates.tail PortBatch.entry028385220.tree 4 true g457 23 7
    (by exact @PortBatch.case028385220) (by exact @boundg457) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385220v5 : LeafCertificates.Entry :=
  ⟨"c16-028385220",PortBatch.entry028385220.tree,5,true,7,LeafCertificates.tail PortBatch.entry028385220.tree 5 true g457 23 7
    (by exact @PortBatch.case028385220) (by exact @boundg457) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g458p2 : Rule (edge g458) :=
  labelled_rule g458 g13 g459 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 13 (by exact @boundg13) (by exact @boundg459) (by decide) (by decide)

def g458p1 : Rule (edge g458) :=
  labelled_rule g458 g460 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg460) (by exact @boundg3) (by decide) (by decide)

def g461p2 : Rule (edge g461) :=
  labelled_rule g461 g3 g459 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg3) (by exact @boundg459) (by decide) (by decide)

def g461p1 : Rule (edge g461) :=
  labelled_rule g461 g462 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg462) (by exact @boundg3) (by decide) (by decide)

theorem boundg463 : Universal (edge g463) 14 :=
  combine_pieces g463 g464 g340 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6]).get
    11 7 (by exact @boundg464) (by exact @boundg340) (by decide) (by decide)

theorem boundg465 : Universal (edge g465) 15 :=
  combine_pieces g465 g466 g340 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7]).get
    11 7 (by exact @boundg466) (by exact @boundg340) (by decide) (by decide)

def g467p0 : Rule (edge g467) :=
  labelled_rule g467 g13 g468 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0]).get
    1 14 (by exact @boundg13) (by exact @boundg468) (by decide) (by decide)

def g467p8 : Rule (edge g467) :=
  labelled_rule g467 g469 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12]).get
    14 1 (by exact @boundg469) (by exact @boundg13) (by decide) (by decide)

def g470p0 : Rule (edge g470) :=
  labelled_rule g470 g13 g471 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0]).get
    1 13 (by exact @boundg13) (by exact @boundg471) (by decide) (by decide)

def g470p1 : Rule (edge g470) :=
  labelled_rule g470 g472 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg472) (by exact @boundg13) (by decide) (by decide)

theorem boundg474 : Universal (edge g474) 11 :=
  combine_pieces g474 g348 g475 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 5 (by exact @boundg348) (by exact @boundg475) (by decide) (by decide)

theorem boundg476 : Universal (edge g476) 11 :=
  combine_pieces g476 g362 g477 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg362) (by exact @boundg477) (by decide) (by decide)

theorem boundg479 : Universal (edge g479) 10 :=
  combine_pieces g479 g348 g480 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 4 (by exact @boundg348) (by exact @boundg480) (by decide) (by decide)

def g478p1 : Rule (edge g478) :=
  labelled_rule g478 g481 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 1 (by exact @boundg481) (by exact @boundg13) (by decide) (by decide)

def g482p0 : Rule (edge g482) :=
  labelled_rule g482 g13 g483 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg13) (by exact @boundg483) (by decide) (by decide)

def g482p1 : Rule (edge g482) :=
  labelled_rule g482 g481 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg481) (by exact @boundg3) (by decide) (by decide)

def g484p0 : Rule (edge g484) :=
  labelled_rule g484 g13 g485 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg13) (by exact @boundg485) (by decide) (by decide)

def g486p0 : Rule (edge g486) :=
  labelled_rule g486 g13 g487 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg13) (by exact @boundg487) (by decide) (by decide)

def g486p3 : Rule (edge g486) :=
  labelled_rule g486 g24 g488 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @boundg24) (by exact @boundg488) (by decide) (by decide)

theorem boundg490 : Universal (edge g490) 6 :=
  LeafCertificates.relabel g490 g488 ([3, 2, 0, 1, 5, 4]).get false (by decide) (by decide) (by exact @boundg488) (by decide)

theorem boundg491 : Universal (edge g491) 6 :=
  combine_pieces g491 g477 g477 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2]).get
    3 3 (by exact @boundg477) (by exact @boundg477) (by decide) (by decide)

theorem boundg492 : Universal (edge g492) 8 :=
  LeafCertificates.relabel g492 g432 ([4, 0, 1, 2, 3, 6, 5]).get true (by decide) (by decide) (by exact @boundg432) (by decide)

def g489p5 : Rule (edge g489) :=
  labelled_rule g489 g3 g493 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg3) (by exact @boundg493) (by decide) (by decide)

def g484p4 : Rule (edge g484) :=
  labelled_rule g484 g24 g494 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6)]).get
    2 7 (by exact @boundg24) (by exact @boundg494) (by decide) (by decide)

theorem boundg495 : Universal (edge g495) 9 :=
  combine_pieces g495 g352 g496 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4]).get
    5 5 (by exact @boundg352) (by exact @boundg496) (by decide) (by decide)

noncomputable def site028385220v12 : LeafCertificates.Entry :=
  ⟨"c16-028385220",PortBatch.entry028385220.tree,12,false,8,LeafCertificates.tail PortBatch.entry028385220.tree 12 false g497 24 8
    (by exact @PortBatch.case028385220) (by exact @boundg497) (by decide) {12,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385220v13 : LeafCertificates.Entry :=
  ⟨"c16-028385220",PortBatch.entry028385220.tree,13,false,8,LeafCertificates.tail PortBatch.entry028385220.tree 13 false g497 24 8
    (by exact @PortBatch.case028385220) (by exact @boundg497) (by decide) {13,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g498p2 : Rule (edge g498) :=
  labelled_rule g498 g13 g499 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 13 (by exact @boundg13) (by exact @boundg499) (by decide) (by decide)

theorem boundg500 : Universal (edge g500) 15 :=
  combine_pieces g500 g501 g211 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 7 (by exact @boundg501) (by exact @boundg211) (by decide) (by decide)

theorem boundg504 : Universal (edge g504) 13 :=
  combine_pieces g504 g501 g222 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 5 (by exact @boundg501) (by exact @boundg222) (by decide) (by decide)

def g502p2 : Rule (edge g502) :=
  labelled_rule g502 g13 g505 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 13 (by exact @boundg13) (by exact @boundg505) (by decide) (by decide)

theorem boundg508 : Universal (edge g508) 11 :=
  combine_pieces g508 g509 g475 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 5 (by exact @boundg509) (by exact @boundg475) (by decide) (by decide)

theorem boundg510 : Universal (edge g510) 11 :=
  combine_pieces g510 g501 g477 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg501) (by exact @boundg477) (by decide) (by decide)

def g506p3 : Rule (edge g506) :=
  labelled_rule g506 g511 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg511) (by exact @boundg3) (by decide) (by decide)

theorem boundg513 : Universal (edge g513) 10 :=
  combine_pieces g513 g509 g235 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 4 (by exact @boundg509) (by exact @boundg235) (by decide) (by decide)

def g512p1 : Rule (edge g512) :=
  labelled_rule g512 g514 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 1 (by exact @boundg514) (by exact @boundg13) (by decide) (by decide)

def g512p2 : Rule (edge g512) :=
  labelled_rule g512 g3 g515 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg515) (by decide) (by decide)

def g512p3 : Rule (edge g512) :=
  labelled_rule g512 g516 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg516) (by exact @boundg3) (by decide) (by decide)

theorem boundg518 : Universal (edge g518) 9 :=
  LeafCertificates.relabel g518 g493 ([0, 2, 3, 4, 5, 1, 6]).get false (by decide) (by decide) (by exact @boundg493) (by decide)

theorem boundg522 : Universal (edge g522) 12 :=
  combine_pieces g522 g501 g52 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg501) (by exact @boundg52) (by decide) (by decide)

def g521p2 : Rule (edge g521) :=
  labelled_rule g521 g3 g505 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg3) (by exact @boundg505) (by decide) (by decide)

theorem boundg523 : Universal (edge g523) 11 :=
  combine_pieces g523 g524 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    11 2 (by exact @boundg524) (by exact @boundg24) (by decide) (by decide)

theorem boundg525 : Universal (edge g525) 12 :=
  combine_pieces g525 g526 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8]).get
    12 2 (by exact @boundg526) (by exact @boundg24) (by decide) (by decide)

def g527p2 : Rule (edge g527) :=
  labelled_rule g527 g3 g499 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg3) (by exact @boundg499) (by decide) (by decide)

theorem boundg528 : Universal (edge g528) 14 :=
  combine_pieces g528 g501 g253 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg501) (by exact @boundg253) (by decide) (by decide)

def g529p1 : Rule (edge g529) :=
  labelled_rule g529 g530 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg530) (by exact @boundg13) (by decide) (by decide)

theorem boundg531 : Universal (edge g531) 17 :=
  combine_pieces g531 g288 g532 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    11 10 (by exact @boundg288) (by exact @boundg532) (by decide) (by decide)

def g533p1 : Rule (edge g533) :=
  labelled_rule g533 g535 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg535) (by exact @boundg13) (by decide) (by decide)

theorem boundg536 : Universal (edge g536) 15 :=
  combine_pieces g536 g532 g234 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg532) (by exact @boundg234) (by decide) (by decide)

def g537p0 : Rule (edge g537) :=
  labelled_rule g537 g3 g539 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg539) (by decide) (by decide)

theorem boundg540 : Universal (edge g540) 11 :=
  combine_pieces g540 g382 g477 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg382) (by exact @boundg477) (by decide) (by decide)

def g542p0 : Rule (edge g542) :=
  labelled_rule g542 g3 g543 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg543) (by decide) (by decide)

def g542p2 : Rule (edge g542) :=
  labelled_rule g542 g13 g545 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg13) (by exact @boundg545) (by decide) (by decide)

def g542p3 : Rule (edge g542) :=
  labelled_rule g542 g546 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg546) (by exact @boundg3) (by decide) (by decide)

def g547p0 : Rule (edge g547) :=
  labelled_rule g547 g3 g548 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg548) (by decide) (by decide)

def g547p5 : Rule (edge g547) :=
  labelled_rule g547 g549 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0)]).get
    10 1 (by exact @boundg549) (by exact @boundg13) (by decide) (by decide)

def g547p6 : Rule (edge g547) :=
  labelled_rule g547 g24 g550 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inr (.inl 8)]).get
    2 9 (by exact @boundg24) (by exact @boundg550) (by decide) (by decide)

def g551p0 : Rule (edge g551) :=
  labelled_rule g551 g3 g552 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg552) (by decide) (by decide)

def g551p4 : Rule (edge g551) :=
  labelled_rule g551 g553 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0)]).get
    9 1 (by exact @boundg553) (by exact @boundg13) (by decide) (by decide)

def g555p0 : Rule (edge g555) :=
  labelled_rule g555 g3 g556 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg556) (by decide) (by decide)

def g555p2 : Rule (edge g555) :=
  labelled_rule g555 g13 g557 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg13) (by exact @boundg557) (by decide) (by decide)

def g551p1 : Rule (edge g551) :=
  labelled_rule g551 g558 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg558) (by exact @boundg3) (by decide) (by decide)

def g560p0 : Rule (edge g560) :=
  labelled_rule g560 g3 g561 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg561) (by decide) (by decide)

def g560p1 : Rule (edge g560) :=
  labelled_rule g560 g562 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    7 1 (by exact @boundg562) (by exact @boundg13) (by decide) (by decide)

def g560p2 : Rule (edge g560) :=
  labelled_rule g560 g13 g563 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg13) (by exact @boundg563) (by decide) (by decide)

noncomputable def site028385221v3 : LeafCertificates.Entry :=
  ⟨"c16-028385221",PortBatch.entry028385221.tree,3,true,8,LeafCertificates.tail PortBatch.entry028385221.tree 3 true g564 24 8
    (by exact @PortBatch.case028385221) (by exact @boundg564) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385221v4 : LeafCertificates.Entry :=
  ⟨"c16-028385221",PortBatch.entry028385221.tree,4,true,8,LeafCertificates.tail PortBatch.entry028385221.tree 4 true g564 24 8
    (by exact @PortBatch.case028385221) (by exact @boundg564) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385221v5 : LeafCertificates.Entry :=
  ⟨"c16-028385221",PortBatch.entry028385221.tree,5,true,8,LeafCertificates.tail PortBatch.entry028385221.tree 5 true g564 24 8
    (by exact @PortBatch.case028385221) (by exact @boundg564) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385221v6 : LeafCertificates.Entry :=
  ⟨"c16-028385221",PortBatch.entry028385221.tree,6,false,8,LeafCertificates.tail PortBatch.entry028385221.tree 6 false g401 24 8
    (by exact @PortBatch.case028385221) (by exact @boundg401) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg566 : Universal (edge g566) 13 :=
  combine_pieces g566 g405 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 3 (by exact @boundg405) (by exact @boundg26) (by decide) (by decide)

def g565p1 : Rule (edge g565) :=
  labelled_rule g565 g567 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg567) (by exact @boundg3) (by decide) (by decide)

def g568p1 : Rule (edge g568) :=
  labelled_rule g568 g570 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg570) (by exact @boundg3) (by decide) (by decide)

theorem boundg571 : Universal (edge g571) 14 :=
  combine_pieces g571 g464 g407 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6]).get
    11 7 (by exact @boundg464) (by exact @boundg407) (by decide) (by decide)

theorem boundg572 : Universal (edge g572) 15 :=
  combine_pieces g572 g466 g407 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7]).get
    11 7 (by exact @boundg466) (by exact @boundg407) (by decide) (by decide)

theorem boundg574 : Universal (edge g574) 15 :=
  combine_pieces g574 g418 g211 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 7 (by exact @boundg418) (by exact @boundg211) (by decide) (by decide)

theorem boundg576 : Universal (edge g576) 13 :=
  combine_pieces g576 g418 g222 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 5 (by exact @boundg418) (by exact @boundg222) (by decide) (by decide)

theorem boundg577 : Universal (edge g577) 14 :=
  combine_pieces g577 g234 g414 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg234) (by exact @boundg414) (by decide) (by decide)

theorem boundg579 : Universal (edge g579) 11 :=
  combine_pieces g579 g414 g475 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @boundg414) (by exact @boundg475) (by decide) (by decide)

theorem boundg580 : Universal (edge g580) 11 :=
  combine_pieces g580 g418 g477 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg418) (by exact @boundg477) (by decide) (by decide)

theorem boundg582 : Universal (edge g582) 10 :=
  combine_pieces g582 g414 g480 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg414) (by exact @boundg480) (by decide) (by decide)

theorem boundg589 : Universal (edge g589) 5 :=
  LeafCertificates.relabel g589 g475 ([1, 2, 0, 4, 3]).get false (by decide) (by decide) (by exact @boundg475) (by decide)

def g588p0 : Rule (edge g588) :=
  labelled_rule g588 g13 g590 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 8 (by exact @boundg13) (by exact @boundg590) (by decide) (by decide)

def g586p4 : Rule (edge g586) :=
  labelled_rule g586 g26 g591 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5)]).get
    3 7 (by exact @boundg26) (by exact @boundg591) (by decide) (by decide)

theorem boundg592 : Universal (edge g592) 9 :=
  combine_pieces g592 g593 g496 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4]).get
    6 5 (by exact @boundg593) (by exact @boundg496) (by decide) (by decide)

theorem boundg595 : Universal (edge g595) 12 :=
  combine_pieces g595 g416 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg416) (by exact @boundg26) (by decide) (by decide)

def g594p1 : Rule (edge g594) :=
  labelled_rule g594 g596 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg596) (by exact @boundg13) (by decide) (by decide)

theorem boundg598 : Universal (edge g598) 12 :=
  combine_pieces g598 g234 g599 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 6 (by exact @boundg234) (by exact @boundg599) (by decide) (by decide)

theorem boundg600 : Universal (edge g600) 12 :=
  combine_pieces g600 g601 g222 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 5 (by exact @boundg601) (by exact @boundg222) (by decide) (by decide)

theorem boundg603 : Universal (edge g603) 10 :=
  combine_pieces g603 g599 g475 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 5 (by exact @boundg599) (by exact @boundg475) (by decide) (by decide)

theorem boundg604 : Universal (edge g604) 10 :=
  combine_pieces g604 g601 g477 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg601) (by exact @boundg477) (by decide) (by decide)

theorem boundg606 : Universal (edge g606) 9 :=
  combine_pieces g606 g599 g480 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 4 (by exact @boundg599) (by exact @boundg480) (by decide) (by decide)

theorem boundg607 : Universal (edge g607) 9 :=
  combine_pieces g607 g601 g45 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg601) (by exact @boundg45) (by decide) (by decide)

theorem boundg609 : Universal (edge g609) 8 :=
  combine_pieces g609 g599 g240 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 3 (by exact @boundg599) (by exact @boundg240) (by decide) (by decide)

theorem boundg610 : Universal (edge g610) 8 :=
  combine_pieces g610 g601 g13 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg601) (by exact @boundg13) (by decide) (by decide)

def g608p2 : Rule (edge g608) :=
  labelled_rule g608 g3 g416 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg416) (by decide) (by decide)

def g611p0 : Rule (edge g611) :=
  labelled_rule g611 g13 g612 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg13) (by exact @boundg612) (by decide) (by decide)

def g613p0 : Rule (edge g613) :=
  labelled_rule g613 g13 g614 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg13) (by exact @boundg614) (by decide) (by decide)

def g611p3 : Rule (edge g611) :=
  labelled_rule g611 g616 g13 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6]).get
    7 1 (by exact @boundg616) (by exact @boundg13) (by decide) (by decide)

theorem boundg619 : Universal (edge g619) 8 :=
  combine_pieces g619 g92 g496 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inr 4]).get
    4 5 (by exact @boundg92) (by exact @boundg496) (by decide) (by decide)

theorem boundg621 : Universal (edge g621) 9 :=
  combine_pieces g621 g599 g235 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 4 (by exact @boundg599) (by exact @boundg235) (by decide) (by decide)

def g620p2 : Rule (edge g620) :=
  labelled_rule g620 g3 g623 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg3) (by exact @boundg623) (by decide) (by decide)

theorem boundg625 : Universal (edge g625) 11 :=
  combine_pieces g625 g314 g599 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    7 6 (by exact @boundg314) (by exact @boundg599) (by decide) (by decide)

theorem boundg626 : Universal (edge g626) 11 :=
  combine_pieces g626 g601 g52 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 4 (by exact @boundg601) (by exact @boundg52) (by decide) (by decide)

def g624p2 : Rule (edge g624) :=
  labelled_rule g624 g3 g627 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg3) (by exact @boundg627) (by decide) (by decide)

def g594p10 : Rule (edge g594) :=
  labelled_rule g594 g3 g628 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg3) (by exact @boundg628) (by decide) (by decide)

theorem boundg630 : Universal (edge g630) 13 :=
  combine_pieces g630 g436 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 3 (by exact @boundg436) (by exact @boundg26) (by decide) (by decide)

def g632p1 : Rule (edge g632) :=
  labelled_rule g632 g633 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg633) (by exact @boundg3) (by decide) (by decide)

theorem boundg634 : Universal (edge g634) 4 :=
  LeafCertificates.relabel g634 g448 ([1, 3, 2, 0]).get false (by decide) (by decide) (by exact @boundg448) (by decide)

theorem boundg637 : Universal (edge g637) 13 :=
  combine_pieces g637 g436 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg436) (by exact @boundg24) (by decide) (by decide)

theorem boundg640 : Universal (edge g640) 9 :=
  LeafCertificates.relabel g640 g509 ([4, 1, 5, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg509) (by decide)

def g642p0 : Rule (edge g642) :=
  labelled_rule g642 g13 g643 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg13) (by exact @boundg643) (by decide) (by decide)

def g642p6 : Rule (edge g642) :=
  labelled_rule g642 g26 g644 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inr (.inl 7)]).get
    3 8 (by exact @boundg26) (by exact @boundg644) (by decide) (by decide)

def g645p0 : Rule (edge g645) :=
  labelled_rule g645 g13 g646 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg13) (by exact @boundg646) (by decide) (by decide)

def g645p5 : Rule (edge g645) :=
  labelled_rule g645 g26 g647 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inr (.inl 6)]).get
    3 7 (by exact @boundg26) (by exact @boundg647) (by decide) (by decide)

def g645p2 : Rule (edge g645) :=
  labelled_rule g645 g3 g436 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg3) (by exact @boundg436) (by decide) (by decide)

theorem boundg651 : Universal (edge g651) 13 :=
  combine_pieces g651 g436 g13 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 1 (by exact @boundg436) (by exact @boundg13) (by decide) (by decide)

theorem boundg656 : Universal (edge g656) 11 :=
  combine_pieces g656 g524 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7]).get
    11 1 (by exact @boundg524) (by exact @boundg13) (by decide) (by decide)

theorem boundg657 : Universal (edge g657) 12 :=
  combine_pieces g657 g526 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8]).get
    12 1 (by exact @boundg526) (by exact @boundg13) (by decide) (by decide)

def g661p0 : Rule (edge g661) :=
  labelled_rule g661 g3 g663 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg663) (by decide) (by decide)

theorem boundg666 : Universal (edge g666) 15 :=
  combine_pieces g666 g234 g667 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 9 (by exact @boundg234) (by exact @boundg667) (by decide) (by decide)

def g668p0 : Rule (edge g668) :=
  labelled_rule g668 g3 g669 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg669) (by decide) (by decide)

def g672p0 : Rule (edge g672) :=
  labelled_rule g672 g3 g673 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg673) (by decide) (by decide)

def g672p6 : Rule (edge g672) :=
  labelled_rule g672 g26 g674 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inr (.inl 7)]).get
    3 9 (by exact @boundg26) (by exact @boundg674) (by decide) (by decide)

noncomputable def site028385228v3 : LeafCertificates.Entry :=
  ⟨"c16-028385228",PortBatch.entry028385228.tree,3,true,8,LeafCertificates.tail PortBatch.entry028385228.tree 3 true g675 24 8
    (by exact @PortBatch.case028385228) (by exact @boundg675) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385228v4 : LeafCertificates.Entry :=
  ⟨"c16-028385228",PortBatch.entry028385228.tree,4,true,8,LeafCertificates.tail PortBatch.entry028385228.tree 4 true g675 24 8
    (by exact @PortBatch.case028385228) (by exact @boundg675) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385228v5 : LeafCertificates.Entry :=
  ⟨"c16-028385228",PortBatch.entry028385228.tree,5,false,7,LeafCertificates.tail PortBatch.entry028385228.tree 5 false g457 23 7
    (by exact @PortBatch.case028385228) (by exact @boundg457) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
