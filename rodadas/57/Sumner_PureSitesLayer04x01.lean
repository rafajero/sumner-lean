import Sumner_LeafCertificates
import Sumner_PureSites04
import Sumner_PureSitesLayer01x01
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x03
import Sumner_PureSitesLayer01x04
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer03x01
import Sumner_PureSitesLayer03x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g402p2 : Rule (edge g402) :=
  labelled_rule g402 g3 g404 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg404) (by decide) (by decide)

def g402p7 : Rule (edge g402) :=
  labelled_rule g402 g406 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12]).get
    15 1 (by exact @boundg406) (by exact @boundg13) (by decide) (by decide)

def g402p1 : Rule (edge g402) :=
  labelled_rule g402 g408 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    17 0 (by exact @boundg408) (by exact @boundg3) (by decide) (by decide)

def g412p0 : Rule (edge g412) :=
  labelled_rule g412 g13 g413 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg13) (by exact @boundg413) (by decide) (by decide)

def g410p1 : Rule (edge g410) :=
  labelled_rule g410 g417 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg417) (by exact @boundg13) (by decide) (by decide)

def g419p1 : Rule (edge g419) :=
  labelled_rule g419 g421 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 1 (by exact @boundg421) (by exact @boundg13) (by decide) (by decide)

def g422p1 : Rule (edge g422) :=
  labelled_rule g422 g423 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg423) (by exact @boundg13) (by decide) (by decide)

def g422p0 : Rule (edge g422) :=
  labelled_rule g422 g13 g424 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg13) (by exact @boundg424) (by decide) (by decide)

def g426p0 : Rule (edge g426) :=
  labelled_rule g426 g13 g427 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg13) (by exact @boundg427) (by decide) (by decide)

def g426p1 : Rule (edge g426) :=
  labelled_rule g426 g428 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 1 (by exact @boundg428) (by exact @boundg13) (by decide) (by decide)

def g430p0 : Rule (edge g430) :=
  labelled_rule g430 g13 g431 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg13) (by exact @boundg431) (by decide) (by decide)

def g434p2 : Rule (edge g434) :=
  labelled_rule g434 g3 g435 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg435) (by decide) (by decide)

def g438p2 : Rule (edge g438) :=
  labelled_rule g438 g3 g440 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg440) (by decide) (by decide)

def g438p8 : Rule (edge g438) :=
  labelled_rule g438 g442 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 0)]).get
    15 1 (by exact @boundg442) (by exact @boundg13) (by decide) (by decide)

def g443p2 : Rule (edge g443) :=
  labelled_rule g443 g3 g445 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg3) (by exact @boundg445) (by decide) (by decide)

theorem boundg447 : Universal (edge g447) 11 :=
  by_window ([g447p2, g447p1] : List (Rule (edge g447))).get 11 3 1 (by decide) (by decide)

def g450p2 : Rule (edge g450) :=
  labelled_rule g450 g3 g451 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg451) (by decide) (by decide)

theorem boundg453 : Universal (edge g453) 18 :=
  by_window ([g453p0, g453p6] : List (Rule (edge g453))).get 18 0 9 (by decide) (by decide)

def g461p6 : Rule (edge g461) :=
  labelled_rule g461 g463 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inl 11]).get
    14 1 (by exact @boundg463) (by exact @boundg13) (by decide) (by decide)

def g458p7 : Rule (edge g458) :=
  labelled_rule g458 g465 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12]).get
    15 1 (by exact @boundg465) (by exact @boundg13) (by decide) (by decide)

def g473p0 : Rule (edge g473) :=
  labelled_rule g473 g13 g474 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 11 (by exact @boundg13) (by exact @boundg474) (by decide) (by decide)

def g473p1 : Rule (edge g473) :=
  labelled_rule g473 g476 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 1 (by exact @boundg476) (by exact @boundg13) (by decide) (by decide)

def g478p0 : Rule (edge g478) :=
  labelled_rule g478 g13 g479 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg13) (by exact @boundg479) (by decide) (by decide)

def g489p0 : Rule (edge g489) :=
  labelled_rule g489 g13 g490 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg13) (by exact @boundg490) (by decide) (by decide)

def g489p2 : Rule (edge g489) :=
  labelled_rule g489 g491 g13 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5]).get
    6 1 (by exact @boundg491) (by exact @boundg13) (by decide) (by decide)

def g489p1 : Rule (edge g489) :=
  labelled_rule g489 g492 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg492) (by exact @boundg3) (by decide) (by decide)

def g482p4 : Rule (edge g482) :=
  labelled_rule g482 g495 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8]).get
    9 1 (by exact @boundg495) (by exact @boundg13) (by decide) (by decide)

def g498p1 : Rule (edge g498) :=
  labelled_rule g498 g500 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg500) (by exact @boundg13) (by decide) (by decide)

def g502p1 : Rule (edge g502) :=
  labelled_rule g502 g504 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg504) (by exact @boundg13) (by decide) (by decide)

def g506p0 : Rule (edge g506) :=
  labelled_rule g506 g13 g508 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 11 (by exact @boundg13) (by exact @boundg508) (by decide) (by decide)

def g506p1 : Rule (edge g506) :=
  labelled_rule g506 g510 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 1 (by exact @boundg510) (by exact @boundg13) (by decide) (by decide)

def g512p0 : Rule (edge g512) :=
  labelled_rule g512 g13 g513 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg13) (by exact @boundg513) (by decide) (by decide)

theorem boundg517 : Universal (edge g517) 9 :=
  combine_pieces g517 g518 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    9 2 (by exact @boundg518) (by exact @boundg24) (by decide) (by decide)

def g521p1 : Rule (edge g521) :=
  labelled_rule g521 g522 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg522) (by exact @boundg13) (by decide) (by decide)

def g521p7 : Rule (edge g521) :=
  labelled_rule g521 g24 g523 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inr (.inl 9)]).get
    2 11 (by exact @boundg24) (by exact @boundg523) (by decide) (by decide)

def g502p8 : Rule (edge g502) :=
  labelled_rule g502 g24 g525 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inr (.inl 10)]).get
    2 12 (by exact @boundg24) (by exact @boundg525) (by decide) (by decide)

def g527p1 : Rule (edge g527) :=
  labelled_rule g527 g528 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 1 (by exact @boundg528) (by exact @boundg13) (by decide) (by decide)

def g529p0 : Rule (edge g529) :=
  labelled_rule g529 g3 g531 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg3) (by exact @boundg531) (by decide) (by decide)

def g533p0 : Rule (edge g533) :=
  labelled_rule g533 g3 g536 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg3) (by exact @boundg536) (by decide) (by decide)

def g537p1 : Rule (edge g537) :=
  labelled_rule g537 g540 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 1 (by exact @boundg540) (by exact @boundg13) (by decide) (by decide)

theorem boundg544 : Universal (edge g544) 6 :=
  LeafCertificates.relabel g544 g491 ([4, 0, 1, 5, 2, 3]).get false (by decide) (by decide) (by exact @boundg491) (by decide)

theorem boundg555 : Universal (edge g555) 8 :=
  by_window ([g555p0, g555p2] : List (Rule (edge g555))).get 8 0 4 (by decide) (by decide)

def g565p2 : Rule (edge g565) :=
  labelled_rule g565 g13 g566 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 13 (by exact @boundg13) (by exact @boundg566) (by decide) (by decide)

def g568p2 : Rule (edge g568) :=
  labelled_rule g568 g3 g566 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg3) (by exact @boundg566) (by decide) (by decide)

def g568p6 : Rule (edge g568) :=
  labelled_rule g568 g571 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inl 11]).get
    14 1 (by exact @boundg571) (by exact @boundg13) (by decide) (by decide)

def g565p7 : Rule (edge g565) :=
  labelled_rule g565 g572 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12]).get
    15 1 (by exact @boundg572) (by exact @boundg13) (by decide) (by decide)

def g573p1 : Rule (edge g573) :=
  labelled_rule g573 g574 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg574) (by exact @boundg13) (by decide) (by decide)

def g575p1 : Rule (edge g575) :=
  labelled_rule g575 g576 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg576) (by exact @boundg13) (by decide) (by decide)

def g575p0 : Rule (edge g575) :=
  labelled_rule g575 g13 g577 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0]).get
    1 14 (by exact @boundg13) (by exact @boundg577) (by decide) (by decide)

def g578p0 : Rule (edge g578) :=
  labelled_rule g578 g13 g579 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 11 (by exact @boundg13) (by exact @boundg579) (by decide) (by decide)

def g578p1 : Rule (edge g578) :=
  labelled_rule g578 g580 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 1 (by exact @boundg580) (by exact @boundg13) (by decide) (by decide)

def g581p0 : Rule (edge g581) :=
  labelled_rule g581 g13 g582 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg13) (by exact @boundg582) (by decide) (by decide)

theorem boundg583 : Universal (edge g583) 10 :=
  LeafCertificates.relabel g583 g428 ([0, 2, 1, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg428) (by decide)

theorem boundg585 : Universal (edge g585) 9 :=
  LeafCertificates.relabel g585 g431 ([2, 0, 1, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg431) (by decide)

theorem boundg587 : Universal (edge g587) 8 :=
  LeafCertificates.relabel g587 g413 ([1, 0, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg413) (by decide)

def g588p3 : Rule (edge g588) :=
  labelled_rule g588 g26 g589 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg26) (by exact @boundg589) (by decide) (by decide)

def g584p4 : Rule (edge g584) :=
  labelled_rule g584 g592 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8]).get
    9 1 (by exact @boundg592) (by exact @boundg13) (by decide) (by decide)

def g594p2 : Rule (edge g594) :=
  labelled_rule g594 g13 g595 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 12 (by exact @boundg13) (by exact @boundg595) (by decide) (by decide)

def g597p0 : Rule (edge g597) :=
  labelled_rule g597 g13 g598 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 12 (by exact @boundg13) (by exact @boundg598) (by decide) (by decide)

def g597p1 : Rule (edge g597) :=
  labelled_rule g597 g600 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg600) (by exact @boundg13) (by decide) (by decide)

def g602p0 : Rule (edge g602) :=
  labelled_rule g602 g13 g603 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg13) (by exact @boundg603) (by decide) (by decide)

def g602p1 : Rule (edge g602) :=
  labelled_rule g602 g604 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 1 (by exact @boundg604) (by exact @boundg13) (by decide) (by decide)

def g605p0 : Rule (edge g605) :=
  labelled_rule g605 g13 g606 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg13) (by exact @boundg606) (by decide) (by decide)

def g605p1 : Rule (edge g605) :=
  labelled_rule g605 g607 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 1 (by exact @boundg607) (by exact @boundg13) (by decide) (by decide)

def g608p0 : Rule (edge g608) :=
  labelled_rule g608 g13 g609 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg13) (by exact @boundg609) (by decide) (by decide)

def g608p1 : Rule (edge g608) :=
  labelled_rule g608 g610 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg610) (by exact @boundg13) (by decide) (by decide)

def g611p1 : Rule (edge g611) :=
  labelled_rule g611 g610 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg610) (by exact @boundg3) (by decide) (by decide)

def g613p3 : Rule (edge g613) :=
  labelled_rule g613 g24 g589 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @boundg24) (by exact @boundg589) (by decide) (by decide)

theorem boundg615 : Universal (edge g615) 8 :=
  LeafCertificates.relabel g615 g492 ([2, 3, 1, 0, 6, 5, 4]).get false (by decide) (by decide) (by exact @boundg492) (by decide)

theorem boundg618 : Universal (edge g618) 8 :=
  LeafCertificates.relabel g618 g609 ([2, 0, 1, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg609) (by decide)

def g617p1 : Rule (edge g617) :=
  labelled_rule g617 g607 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg607) (by exact @boundg3) (by decide) (by decide)

def g617p4 : Rule (edge g617) :=
  labelled_rule g617 g619 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7]).get
    8 1 (by exact @boundg619) (by exact @boundg13) (by decide) (by decide)

def g620p0 : Rule (edge g620) :=
  labelled_rule g620 g13 g621 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg13) (by exact @boundg621) (by decide) (by decide)

theorem boundg622 : Universal (edge g622) 9 :=
  LeafCertificates.relabel g622 g607 ([0, 2, 1, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg607) (by decide)

def g624p0 : Rule (edge g624) :=
  labelled_rule g624 g13 g625 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 11 (by exact @boundg13) (by exact @boundg625) (by decide) (by decide)

def g624p1 : Rule (edge g624) :=
  labelled_rule g624 g626 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 1 (by exact @boundg626) (by exact @boundg13) (by decide) (by decide)

def g629p2 : Rule (edge g629) :=
  labelled_rule g629 g13 g630 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 13 (by exact @boundg13) (by exact @boundg630) (by decide) (by decide)

def g632p2 : Rule (edge g632) :=
  labelled_rule g632 g26 g634 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3)]).get
    3 4 (by exact @boundg26) (by exact @boundg634) (by decide) (by decide)

def g635p2 : Rule (edge g635) :=
  labelled_rule g635 g13 g637 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 13 (by exact @boundg13) (by exact @boundg637) (by decide) (by decide)

theorem boundg639 : Universal (edge g639) 11 :=
  combine_pieces g639 g640 g475 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 5 (by exact @boundg640) (by exact @boundg475) (by decide) (by decide)

theorem boundg645 : Universal (edge g645) 14 :=
  by_window ([g645p0, g645p5, g645p2] : List (Rule (edge g645))).get 14 0 7 (by decide) (by decide)

theorem boundg649 : Universal (edge g649) 10 :=
  combine_pieces g649 g640 g235 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 4 (by exact @boundg640) (by exact @boundg235) (by decide) (by decide)

def g648p2 : Rule (edge g648) :=
  labelled_rule g648 g3 g651 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg651) (by decide) (by decide)

theorem boundg652 : Universal (edge g652) 9 :=
  combine_pieces g652 g518 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inl 6]).get
    9 1 (by exact @boundg518) (by exact @boundg13) (by decide) (by decide)

def g654p2 : Rule (edge g654) :=
  labelled_rule g654 g3 g637 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg3) (by exact @boundg637) (by decide) (by decide)

def g654p7 : Rule (edge g654) :=
  labelled_rule g654 g26 g656 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8)]).get
    3 11 (by exact @boundg26) (by exact @boundg656) (by decide) (by decide)

def g635p8 : Rule (edge g635) :=
  labelled_rule g635 g26 g657 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inr (.inl 9)]).get
    3 12 (by exact @boundg26) (by exact @boundg657) (by decide) (by decide)

def g658p2 : Rule (edge g658) :=
  labelled_rule g658 g3 g630 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg3) (by exact @boundg630) (by decide) (by decide)

def g661p2 : Rule (edge g661) :=
  labelled_rule g661 g13 g445 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 13 (by exact @boundg13) (by exact @boundg445) (by decide) (by decide)

def g664p2 : Rule (edge g664) :=
  labelled_rule g664 g13 g451 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 12 (by exact @boundg13) (by exact @boundg451) (by decide) (by decide)

def g664p0 : Rule (edge g664) :=
  labelled_rule g664 g3 g666 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg3) (by exact @boundg666) (by decide) (by decide)

theorem boundg672 : Universal (edge g672) 18 :=
  by_window ([g672p0, g672p6] : List (Rule (edge g672))).get 18 0 9 (by decide) (by decide)

def g676p7 : Rule (edge g676) :=
  labelled_rule g676 g681 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12]).get
    15 1 (by exact @boundg681) (by exact @boundg13) (by decide) (by decide)

noncomputable def site028385228v10 : LeafCertificates.Entry :=
  ⟨"c16-028385228",PortBatch.entry028385228.tree,10,true,8,LeafCertificates.tail PortBatch.entry028385228.tree 10 true g682 24 8
    (by exact @PortBatch.case028385228) (by exact @boundg682) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385228v11 : LeafCertificates.Entry :=
  ⟨"c16-028385228",PortBatch.entry028385228.tree,11,true,8,LeafCertificates.tail PortBatch.entry028385228.tree 11 true g682 24 8
    (by exact @PortBatch.case028385228) (by exact @boundg682) (by decide) {11,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385228v12 : LeafCertificates.Entry :=
  ⟨"c16-028385228",PortBatch.entry028385228.tree,12,false,7,LeafCertificates.tail PortBatch.entry028385228.tree 12 false g683 23 7
    (by exact @PortBatch.case028385228) (by exact @boundg683) (by decide) {12,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385228v13 : LeafCertificates.Entry :=
  ⟨"c16-028385228",PortBatch.entry028385228.tree,13,false,7,LeafCertificates.tail PortBatch.entry028385228.tree 13 false g683 23 7
    (by exact @PortBatch.case028385228) (by exact @boundg683) (by decide) {13,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g694p0 : Rule (edge g694) :=
  labelled_rule g694 g3 g695 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg695) (by decide) (by decide)

def g698p0 : Rule (edge g698) :=
  labelled_rule g698 g3 g699 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg699) (by decide) (by decide)

theorem boundg705 : Universal (edge g705) 8 :=
  by_window ([g705p0, g705p2] : List (Rule (edge g705))).get 8 0 4 (by decide) (by decide)

def g702p0 : Rule (edge g702) :=
  labelled_rule g702 g3 g707 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg3) (by exact @boundg707) (by decide) (by decide)

def g710p2 : Rule (edge g710) :=
  labelled_rule g710 g24 g711 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 13 (by exact @boundg24) (by exact @boundg711) (by decide) (by decide)

def g713p0 : Rule (edge g713) :=
  labelled_rule g713 g13 g715 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0]).get
    1 13 (by exact @boundg13) (by exact @boundg715) (by decide) (by decide)

def g713p7 : Rule (edge g713) :=
  labelled_rule g713 g716 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inl 11]).get
    13 1 (by exact @boundg716) (by exact @boundg13) (by decide) (by decide)

theorem boundg720 : Universal (edge g720) 12 :=
  combine_pieces g720 g721 g348 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    7 7 (by exact @boundg721) (by exact @boundg348) (by decide) (by decide)

theorem boundg726 : Universal (edge g726) 9 :=
  ScoreSeed.by_scores ([g726p1, g726p2] : List (Rule (edge g726))).get 9 4 4 (by decide) middle110

def g719p6 : Rule (edge g719) :=
  labelled_rule g719 g729 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10]).get
    12 1 (by exact @boundg729) (by exact @boundg13) (by decide) (by decide)

def g710p7 : Rule (edge g710) :=
  labelled_rule g710 g731 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12]).get
    15 1 (by exact @boundg731) (by exact @boundg13) (by decide) (by decide)

def g732p0 : Rule (edge g732) :=
  labelled_rule g732 g13 g733 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0]).get
    1 15 (by exact @boundg13) (by exact @boundg733) (by decide) (by decide)

def g732p1 : Rule (edge g732) :=
  labelled_rule g732 g734 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg734) (by exact @boundg13) (by decide) (by decide)

def g735p0 : Rule (edge g735) :=
  labelled_rule g735 g13 g737 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0]).get
    1 13 (by exact @boundg13) (by exact @boundg737) (by decide) (by decide)

def g735p1 : Rule (edge g735) :=
  labelled_rule g735 g738 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg738) (by exact @boundg13) (by decide) (by decide)

def g739p0 : Rule (edge g739) :=
  labelled_rule g739 g13 g740 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 12 (by exact @boundg13) (by exact @boundg740) (by decide) (by decide)

def g739p1 : Rule (edge g739) :=
  labelled_rule g739 g741 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg741) (by exact @boundg13) (by decide) (by decide)

def g742p0 : Rule (edge g742) :=
  labelled_rule g742 g13 g743 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 11 (by exact @boundg13) (by exact @boundg743) (by decide) (by decide)

def g742p1 : Rule (edge g742) :=
  labelled_rule g742 g741 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg741) (by exact @boundg3) (by decide) (by decide)

def g742p5 : Rule (edge g742) :=
  labelled_rule g742 g744 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9]).get
    11 1 (by exact @boundg744) (by exact @boundg13) (by decide) (by decide)

noncomputable def site028385229v11 : LeafCertificates.Entry :=
  ⟨"c16-028385229",PortBatch.entry028385229.tree,11,false,8,LeafCertificates.tail PortBatch.entry028385229.tree 11 false g682 24 8
    (by exact @PortBatch.case028385229) (by exact @boundg682) (by decide) {11,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385229v12 : LeafCertificates.Entry :=
  ⟨"c16-028385229",PortBatch.entry028385229.tree,12,false,8,LeafCertificates.tail PortBatch.entry028385229.tree 12 false g682 24 8
    (by exact @PortBatch.case028385229) (by exact @boundg682) (by decide) {12,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385229v13 : LeafCertificates.Entry :=
  ⟨"c16-028385229",PortBatch.entry028385229.tree,13,false,8,LeafCertificates.tail PortBatch.entry028385229.tree 13 false g682 24 8
    (by exact @PortBatch.case028385229) (by exact @boundg682) (by decide) {13,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g747p2 : Rule (edge g747) :=
  labelled_rule g747 g24 g637 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 13 (by exact @boundg24) (by exact @boundg637) (by decide) (by decide)

theorem boundg750 : Universal (edge g750) 13 :=
  combine_pieces g750 g640 g348 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 7 (by exact @boundg640) (by exact @boundg348) (by decide) (by decide)

def g757p6 : Rule (edge g757) :=
  labelled_rule g757 g26 g759 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inr (.inl 7)]).get
    3 9 (by exact @boundg26) (by exact @boundg759) (by decide) (by decide)

def g761p0 : Rule (edge g761) :=
  labelled_rule g761 g13 g762 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg13) (by exact @boundg762) (by decide) (by decide)

def g761p5 : Rule (edge g761) :=
  labelled_rule g761 g26 g763 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inr (.inl 6)]).get
    3 7 (by exact @boundg26) (by exact @boundg763) (by decide) (by decide)

def g768p2 : Rule (edge g768) :=
  labelled_rule g768 g24 g451 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 12 (by exact @boundg24) (by exact @boundg451) (by decide) (by decide)

theorem boundg773 : Universal (edge g773) 12 :=
  by_window ([g773p3, g773p0] : List (Rule (edge g773))).get 12 0 5 (by decide) (by decide)

def g771p0 : Rule (edge g771) :=
  labelled_rule g771 g3 g776 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg3) (by exact @boundg776) (by decide) (by decide)

theorem boundg778 : Universal (edge g778) 10 :=
  by_window ([g778p2, g778p5] : List (Rule (edge g778))).get 10 0 4 (by decide) (by decide)

theorem boundg783 : Universal (edge g783) 15 :=
  combine_pieces g783 g640 g667 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    9 9 (by exact @boundg640) (by exact @boundg667) (by decide) (by decide)

def g782p2 : Rule (edge g782) :=
  labelled_rule g782 g26 g785 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 13 (by exact @boundg26) (by exact @boundg785) (by decide) (by decide)

def g786p0 : Rule (edge g786) :=
  labelled_rule g786 g13 g788 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0]).get
    1 14 (by exact @boundg13) (by exact @boundg788) (by decide) (by decide)

def g791p0 : Rule (edge g791) :=
  labelled_rule g791 g13 g792 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg13) (by exact @boundg792) (by decide) (by decide)

theorem boundg793 : Universal (edge g793) 6 :=
  LeafCertificates.relabel g793 g490 ([2, 3, 0, 1, 5, 4]).get false (by decide) (by decide) (by exact @boundg490) (by decide)

def g794p0 : Rule (edge g794) :=
  labelled_rule g794 g13 g795 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg13) (by exact @boundg795) (by decide) (by decide)

def g797p0 : Rule (edge g797) :=
  labelled_rule g797 g13 g798 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg13) (by exact @boundg798) (by decide) (by decide)

theorem boundg803 : Universal (edge g803) 12 :=
  combine_pieces g803 g667 g804 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 5 (by exact @boundg667) (by exact @boundg804) (by decide) (by decide)

def g805p4 : Rule (edge g805) :=
  labelled_rule g805 g806 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9]).get
    10 1 (by exact @boundg806) (by exact @boundg13) (by decide) (by decide)

def g805p0 : Rule (edge g805) :=
  labelled_rule g805 g13 g807 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 11 (by exact @boundg13) (by exact @boundg807) (by decide) (by decide)

def g805p2 : Rule (edge g805) :=
  labelled_rule g805 g3 g785 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg785) (by decide) (by decide)

noncomputable def site028385236v10 : LeafCertificates.Entry :=
  ⟨"c16-028385236",PortBatch.entry028385236.tree,10,true,8,LeafCertificates.tail PortBatch.entry028385236.tree 10 true g812 24 8
    (by exact @PortBatch.case028385236) (by exact @boundg812) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385236v11 : LeafCertificates.Entry :=
  ⟨"c16-028385236",PortBatch.entry028385236.tree,11,false,8,LeafCertificates.tail PortBatch.entry028385236.tree 11 false g813 24 8
    (by exact @PortBatch.case028385236) (by exact @boundg813) (by decide) {11,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385236v12 : LeafCertificates.Entry :=
  ⟨"c16-028385236",PortBatch.entry028385236.tree,12,false,8,LeafCertificates.tail PortBatch.entry028385236.tree 12 false g813 24 8
    (by exact @PortBatch.case028385236) (by exact @boundg813) (by decide) {12,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385236v13 : LeafCertificates.Entry :=
  ⟨"c16-028385236",PortBatch.entry028385236.tree,13,false,8,LeafCertificates.tail PortBatch.entry028385236.tree 13 false g813 24 8
    (by exact @PortBatch.case028385236) (by exact @boundg813) (by decide) {13,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g815p2 : Rule (edge g815) :=
  labelled_rule g815 g26 g816 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 12 (by exact @boundg26) (by exact @boundg816) (by decide) (by decide)

theorem boundg828 : Universal (edge g828) 14 :=
  by_window ([g828p0, g828p2, g828p3] : List (Rule (edge g828))).get 14 0 7 (by decide) (by decide)

def g825p7 : Rule (edge g825) :=
  labelled_rule g825 g831 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg831) (by exact @boundg3) (by decide) (by decide)

noncomputable def site028387620v8 : LeafCertificates.Entry :=
  ⟨"c16-028387620",PortBatch.entry028387620.tree,8,true,0,LeafCertificates.tail PortBatch.entry028387620.tree 8 true g834 17 0
    (by exact @PortBatch.case028387620) (by exact @boundg834) (by decide) {8,0,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g836p8 : Rule (edge g836) :=
  labelled_rule g836 g837 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg837) (by exact @boundg3) (by decide) (by decide)

theorem boundg838 : Universal (edge g838) 14 :=
  combine_pieces g838 g839 g721 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    10 7 (by exact @boundg839) (by exact @boundg721) (by decide) (by decide)

def g840p7 : Rule (edge g840) :=
  labelled_rule g840 g841 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg841) (by exact @boundg3) (by decide) (by decide)

theorem boundg843 : Universal (edge g843) 13 :=
  combine_pieces g843 g414 g721 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 7 (by exact @boundg414) (by exact @boundg721) (by decide) (by decide)

def g844p1 : Rule (edge g844) :=
  labelled_rule g844 g846 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg846) (by exact @boundg13) (by decide) (by decide)

def g848p1 : Rule (edge g848) :=
  labelled_rule g848 g850 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 1 (by exact @boundg850) (by exact @boundg13) (by decide) (by decide)

def g851p4 : Rule (edge g851) :=
  labelled_rule g851 g853 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg853) (by exact @boundg3) (by decide) (by decide)

def g855p0 : Rule (edge g855) :=
  labelled_rule g855 g24 g856 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg24) (by exact @boundg856) (by decide) (by decide)

theorem boundg857 : Universal (edge g857) 10 :=
  combine_pieces g857 g858 g222 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4]).get
    6 5 (by exact @boundg858) (by exact @boundg222) (by decide) (by decide)

def g855p4 : Rule (edge g855) :=
  labelled_rule g855 g13 g859 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg13) (by exact @boundg859) (by decide) (by decide)

def g861p4 : Rule (edge g861) :=
  labelled_rule g861 g3 g859 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg859) (by decide) (by decide)

def g863p0 : Rule (edge g863) :=
  labelled_rule g863 g24 g864 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 8 (by exact @boundg24) (by exact @boundg864) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
