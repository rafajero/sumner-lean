import Sumner_LeafCertificates
import Sumner_PureSites04
import Sumner_PureSitesLayer01x01
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x03

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg400 : Universal (edge g400) 15 :=
  LeafCertificates.relabel g400 PortBatch.g121 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg121) (by decide)

theorem boundg401 : Universal (edge g401) 24 :=
  LeafCertificates.relabel g401 PortBatch.g131 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg131) (by decide)

theorem middle46 : PortOrder.Middle (edge g403) 24 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g403) middle46grade 24 10 14 {8}
    [(7,8,false,0), (10,8,true,0), (0,7,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (9,8,false,0), (13,7,false,0), (14,0,true,0), (11,8,true,0), (12,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g403) (edge g13) middle46grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg405 : Universal (edge g405) 13 :=
  LeafCertificates.relabel g405 PortBatch.g230 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg230) (by decide)

theorem boundg407 : Universal (edge g407) 7 :=
  LeafCertificates.relabel g407 g211 ([0, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg211) (by decide)

theorem boundg409 : Universal (edge g409) 12 :=
  LeafCertificates.relabel g409 PortBatch.g135 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg135) (by decide)

theorem middle47 : PortOrder.Middle (edge g410) 25 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g410) middle47grade 25 10 13 {1}
    [(0,1,false,0), (2,1,false,0), (8,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (13,8,true,0), (9,8,false,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (14,0,false,0), (7,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g410) (edge g13) middle47grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg414 : Universal (edge g414) 8 :=
  LeafCertificates.relabel g414 PortBatch.g119 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

theorem boundg415 : Universal (edge g415) 7 :=
  LeafCertificates.relabel g415 PortPilot.g23 ([1, 0, 5, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg23) (by decide)

theorem boundg416 : Universal (edge g416) 12 :=
  LeafCertificates.relabel g416 PortBatch.g256 ([0, 6, 7, 1, 2, 3, 4, 5, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg256) (by decide)

theorem boundg418 : Universal (edge g418) 10 :=
  LeafCertificates.relabel g418 PortBatch.g383 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg383) (by decide)

theorem middle48 : PortOrder.Middle (edge g419) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g419) middle48grade 24 10 13 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (13,0,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (12,7,true,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g419) (edge g13) middle48grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle49 : PortOrder.Middle (edge g422) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g422) middle49grade 21 9 11 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (12,0,false,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,6,true,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g422) (edge g13) middle49grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle50 : PortOrder.Middle (edge g426) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g426) middle50grade 18 8 9 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (11,0,false,0), (3,2,true,0), (6,5,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (10,5,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g426) (edge g13) middle50grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg432 : Universal (edge g432) 8 :=
  LeafCertificates.relabel g432 PortPilot.g19 ([1, 2, 3, 4, 0, 6, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg19) (by decide)

theorem boundg433 : Universal (edge g433) 12 :=
  LeafCertificates.relabel g433 PortPilot.g85 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortPilot.boundg85) (by decide)

theorem middle51 : PortOrder.Middle (edge g434) 25 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g434) middle51grade 25 9 13 {9}
    [(8,9,true,0), (11,9,false,0), (0,8,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (12,9,false,0), (7,1,true,0), (13,9,false,0), (14,0,false,0), (10,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g434) (edge g13) middle51grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg436 : Universal (edge g436) 13 :=
  LeafCertificates.relabel g436 PortBatch.g471 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg471) (by decide)

theorem boundg437 : Universal (edge g437) 16 :=
  LeafCertificates.relabel g437 PortBatch.g127 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg127) (by decide)

theorem middle52 : PortOrder.Middle (edge g439) 24 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g439) middle52grade 24 10 14 {9}
    [(8,9,false,0), (10,9,false,0), (0,8,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (14,8,false,0), (7,1,false,0), (11,9,true,0), (12,9,true,0), (13,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g439) (edge g13) middle52grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg441 : Universal (edge g441) 12 :=
  LeafCertificates.relabel g441 PortBatch.g125 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg125) (by decide)

theorem middle53 : PortOrder.Middle (edge g444) 22 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g444) middle53grade 22 9 13 {8}
    [(7,8,false,0), (9,8,false,0), (0,7,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (13,7,false,0), (6,1,false,0), (10,8,true,0), (11,8,true,0), (12,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g444) (edge g13) middle53grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg448 : Universal (edge g448) 4 :=
  LeafCertificates.relabel g448 PortBatch.g312 ([1, 0, 3, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg312) (by decide)

theorem boundg449 : Universal (edge g449) 7 :=
  LeafCertificates.relabel g449 g295 ([0, 1, 5, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg295) (by decide)

theorem middle54 : PortOrder.Middle (edge g450) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g450) middle54grade 20 8 10 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (3,2,true,0), (4,2,true,0), (12,6,true,0), (7,6,false,0), (8,7,true,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g450) (edge g13) middle54grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg454 : Universal (edge g454) 11 :=
  LeafCertificates.relabel g454 PortBatch.g155 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg155) (by decide)

theorem boundg455 : Universal (edge g455) 9 :=
  combine_pieces g455 g308 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inl 6]).get
    9 1 (by exact @boundg308) (by exact @boundg13) (by decide) (by decide)

theorem boundg456 : Universal (edge g456) 11 :=
  combine_pieces g456 g305 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7]).get
    11 1 (by exact @boundg305) (by exact @boundg13) (by decide) (by decide)

theorem boundg457 : Universal (edge g457) 23 :=
  LeafCertificates.relabel g457 PortBatch.g167 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg167) (by decide)

theorem middle55 : PortOrder.Middle (edge g458) 23 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g458) middle55grade 23 8 12 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (5,2,true,0), (13,7,true,0), (14,0,false,0), (11,8,false,0), (12,8,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g458) (edge g13) middle55grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg459 : Universal (edge g459) 13 :=
  combine_pieces g459 g338 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 3 (by exact @boundg338) (by exact @boundg26) (by decide) (by decide)

theorem boundg460 : Universal (edge g460) 16 :=
  LeafCertificates.relabel g460 PortBatch.g165 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg165) (by decide)

theorem middle56 : PortOrder.Middle (edge g461) 22 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g461) middle56grade 22 8 12 {7}
    [(6,7,true,0), (10,7,false,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (11,7,false,0), (12,6,true,0), (13,0,false,0), (8,7,true,0), (9,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g461) (edge g13) middle56grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg462 : Universal (edge g462) 15 :=
  LeafCertificates.relabel g462 PortBatch.g212 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @PortBatch.boundg212) (by decide)

theorem boundg464 : Universal (edge g464) 11 :=
  LeafCertificates.relabel g464 PortBatch.g623 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg623) (by decide)

theorem boundg466 : Universal (edge g466) 11 :=
  LeafCertificates.relabel g466 PortBatch.g321 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg321) (by decide)

theorem middle57 : PortOrder.Middle (edge g467) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g467) middle57grade 24 10 13 {9}
    [(8,9,true,0), (11,9,false,0), (12,9,false,0), (0,8,false,0), (13,8,true,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (14,0,false,0), (7,1,true,0), (10,9,true,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g467) (edge g13) middle57grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg468 : Universal (edge g468) 14 :=
  combine_pieces g468 g288 g348 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    11 7 (by exact @boundg288) (by exact @boundg348) (by decide) (by decide)

theorem boundg469 : Universal (edge g469) 14 :=
  combine_pieces g469 g215 g352 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    12 5 (by exact @boundg215) (by exact @boundg352) (by decide) (by decide)

theorem middle58 : PortOrder.Middle (edge g470) 22 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g470) middle58grade 22 9 12 {8}
    [(7,8,true,0), (10,8,false,0), (11,8,false,0), (0,7,false,0), (12,7,true,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (13,0,false,0), (6,1,true,0), (5,2,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g470) (edge g13) middle58grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg471 : Universal (edge g471) 13 :=
  combine_pieces g471 g234 g348 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 7 (by exact @boundg234) (by exact @boundg348) (by decide) (by decide)

theorem boundg472 : Universal (edge g472) 13 :=
  combine_pieces g472 g362 g222 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 5 (by exact @boundg362) (by exact @boundg222) (by decide) (by decide)

theorem middle59 : PortOrder.Middle (edge g473) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g473) middle59grade 20 9 10 {7}
    [(6,7,true,0), (9,7,false,0), (10,7,false,0), (0,6,false,0), (11,6,true,0), (1,0,true,0), (12,0,false,0), (2,1,false,0), (3,2,true,0), (5,1,true,0), (4,2,false,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g473) (edge g13) middle59grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg475 : Universal (edge g475) 5 :=
  LeafCertificates.relabel g475 g242 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg242) (by decide)

theorem boundg477 : Universal (edge g477) 3 :=
  LeafCertificates.relabel g477 g240 ([0, 2, 1]).get false (by decide) (by decide) (by exact @boundg240) (by decide)

theorem middle60 : PortOrder.Middle (edge g478) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g478) middle60grade 18 8 9 {6}
    [(5,6,true,0), (8,6,false,0), (9,6,false,0), (0,5,false,0), (10,5,true,0), (1,0,true,0), (11,0,false,0), (2,1,false,0), (3,2,false,0), (4,1,true,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g478) (edge g13) middle60grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg480 : Universal (edge g480) 4 :=
  LeafCertificates.relabel g480 PortPilot.g12 ([1, 0, 3, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

theorem boundg481 : Universal (edge g481) 10 :=
  LeafCertificates.relabel g481 g366 ([0, 2, 1, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg366) (by decide)

def g478p3 : Rule (edge g478) :=
  labelled_rule g478 g3 g368 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg3) (by exact @boundg368) (by decide) (by decide)

theorem middle61 : PortOrder.Middle (edge g482) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g482) middle61grade 16 7 8 {5}
    [(4,5,true,0), (7,5,false,0), (8,5,false,0), (0,4,false,0), (9,4,true,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (10,0,false,0), (6,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g482) (edge g13) middle61grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg483 : Universal (edge g483) 9 :=
  LeafCertificates.relabel g483 g369 ([2, 0, 1, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg369) (by decide)

theorem boundg485 : Universal (edge g485) 8 :=
  LeafCertificates.relabel g485 g347 ([1, 0, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg347) (by decide)

theorem boundg487 : Universal (edge g487) 7 :=
  LeafCertificates.relabel g487 PortBatch.g470 ([4, 1, 0, 3, 5, 6, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg470) (by decide)

theorem boundg488 : Universal (edge g488) 6 :=
  LeafCertificates.relabel g488 PortBatch.g231 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg231) (by decide)

theorem middle62 : PortOrder.Middle (edge g489) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g489) middle62grade 10 4 5 {2}
    [(0,2,false,0), (3,2,false,0), (1,0,true,0), (4,3,true,0), (7,0,false,0), (5,3,false,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g489) (edge g13) middle62grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg493 : Universal (edge g493) 9 :=
  LeafCertificates.relabel g493 PortBatch.g517 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg517) (by decide)

theorem boundg494 : Universal (edge g494) 7 :=
  LeafCertificates.relabel g494 PortBatch.g229 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg229) (by decide)

theorem boundg496 : Universal (edge g496) 5 :=
  LeafCertificates.relabel g496 g286 ([1, 0, 3, 4, 2]).get true (by decide) (by decide) (by exact @boundg286) (by decide)

def g473p4 : Rule (edge g473) :=
  labelled_rule g473 g3 g364 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg3) (by exact @boundg364) (by decide) (by decide)

def g470p5 : Rule (edge g470) :=
  labelled_rule g470 g3 g358 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg3) (by exact @boundg358) (by decide) (by decide)

def g467p6 : Rule (edge g467) :=
  labelled_rule g467 g3 g353 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg3) (by exact @boundg353) (by decide) (by decide)

theorem boundg497 : Universal (edge g497) 24 :=
  LeafCertificates.relabel g497 PortPilot.g57 ([0, 7, 8, 9, 10, 11, 12, 13, 1, 2, 3, 4, 5, 6, 14]).get false (by decide) (by decide) (by exact @PortPilot.boundg57) (by decide)

theorem middle63 : PortOrder.Middle (edge g498) 23 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g498) middle63grade 23 8 12 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (8,0,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (5,2,true,0), (7,1,true,0), (14,0,false,0), (12,9,false,0), (13,9,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g498) (edge g13) middle63grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg499 : Universal (edge g499) 13 :=
  combine_pieces g499 g373 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 3 (by exact @boundg373) (by exact @boundg26) (by decide) (by decide)

theorem boundg501 : Universal (edge g501) 11 :=
  LeafCertificates.relabel g501 PortBatch.g408 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg408) (by decide)

theorem middle64 : PortOrder.Middle (edge g503) 21 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g503) middle64grade 21 9 12 {8}
    [(7,8,false,0), (11,8,true,0), (9,8,false,0), (0,7,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (10,8,false,0), (6,1,false,0), (13,0,true,0), (5,2,true,0), (12,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g503) (edge g13) middle64grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg505 : Universal (edge g505) 13 :=
  combine_pieces g505 g373 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg373) (by exact @boundg24) (by decide) (by decide)

theorem middle65 : PortOrder.Middle (edge g507) 18 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g507) middle65grade 18 8 10 {7}
    [(6,7,false,0), (8,7,false,0), (9,7,false,0), (0,6,true,0), (1,0,false,0), (2,1,true,0), (4,2,true,0), (3,2,false,0), (5,1,false,0), (12,0,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g507) (edge g13) middle65grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg509 : Universal (edge g509) 9 :=
  LeafCertificates.relabel g509 PortBatch.g379 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg511 : Universal (edge g511) 16 :=
  LeafCertificates.relabel g511 PortBatch.g405 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @PortBatch.boundg405) (by decide)

theorem middle66 : PortOrder.Middle (edge g512) 17 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g512) middle66grade 17 6 8 {6}
    [(5,6,true,0), (7,6,true,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (8,6,true,0), (4,1,true,0), (9,6,false,0), (11,0,false,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g512) (edge g13) middle66grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg514 : Universal (edge g514) 11 :=
  LeafCertificates.relabel g514 PortBatch.g407 ([0, 2, 1, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg407) (by decide)

theorem boundg515 : Universal (edge g515) 13 :=
  combine_pieces g515 g373 g13 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 1 (by exact @boundg373) (by exact @boundg13) (by decide) (by decide)

theorem boundg516 : Universal (edge g516) 15 :=
  LeafCertificates.relabel g516 PortBatch.g409 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg409) (by decide)

theorem middle67 : PortOrder.Middle (edge g521) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g521) middle67grade 20 8 10 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (10,7,false,0), (5,1,true,0), (12,0,false,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g521) (edge g13) middle67grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg524 : Universal (edge g524) 11 :=
  LeafCertificates.relabel g524 PortBatch.g104 ([0, 2, 3, 4, 5, 6, 1, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg104) (by decide)

theorem boundg526 : Universal (edge g526) 12 :=
  LeafCertificates.relabel g526 g248 ([0, 2, 3, 4, 5, 6, 7, 1, 8]).get false (by decide) (by decide) (by exact @boundg248) (by decide)

theorem middle68 : PortOrder.Middle (edge g527) 22 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g527) middle68grade 22 8 12 {8}
    [(7,8,true,0), (11,8,false,0), (0,7,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (12,8,false,0), (6,1,true,0), (13,0,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g527) (edge g13) middle68grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle69 : PortOrder.Middle (edge g529) 23 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g529) middle69grade 23 8 12 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (8,0,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (7,1,true,0), (14,8,true,0), (5,2,true,0), (12,9,false,0), (13,9,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g529) (edge g13) middle69grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g529p2 : Rule (edge g529) :=
  labelled_rule g529 g13 g380 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 13 (by exact @boundg13) (by exact @boundg380) (by decide) (by decide)

theorem boundg530 : Universal (edge g530) 15 :=
  combine_pieces g530 g382 g211 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 7 (by exact @boundg382) (by exact @boundg211) (by decide) (by decide)

theorem boundg532 : Universal (edge g532) 10 :=
  LeafCertificates.relabel g532 PortBatch.g93 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg93) (by decide)

theorem middle70 : PortOrder.Middle (edge g534) 21 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g534) middle70grade 21 9 12 {8}
    [(7,8,false,0), (9,8,false,0), (10,8,false,0), (0,7,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (13,7,false,0), (6,1,false,0), (11,8,true,0), (5,2,true,0), (12,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g534) (edge g13) middle70grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg535 : Universal (edge g535) 13 :=
  combine_pieces g535 g382 g222 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 5 (by exact @boundg382) (by exact @boundg222) (by decide) (by decide)

def g533p2 : Rule (edge g533) :=
  labelled_rule g533 g13 g386 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 13 (by exact @boundg13) (by exact @boundg386) (by decide) (by decide)

theorem middle71 : PortOrder.Middle (edge g538) 18 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g538) middle71grade 18 8 10 {7}
    [(6,7,false,0), (8,7,false,0), (9,7,false,0), (0,6,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (12,6,false,0), (5,1,false,0), (4,2,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g538) (edge g13) middle71grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg539 : Universal (edge g539) 12 :=
  LeafCertificates.relabel g539 PortBatch.g173 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @PortBatch.boundg173) (by decide)

theorem middle72 : PortOrder.Middle (edge g542) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g542) middle72grade 10 4 5 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (3,2,true,0), (7,6,true,0), (4,2,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g542) (edge g13) middle72grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg543 : Universal (edge g543) 7 :=
  LeafCertificates.relabel g543 PortPilot.g67 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortPilot.boundg67) (by decide)

theorem boundg545 : Universal (edge g545) 6 :=
  LeafCertificates.relabel g545 PortBatch.g126 ([0, 1, 4, 2, 3, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg126) (by decide)

theorem boundg546 : Universal (edge g546) 9 :=
  LeafCertificates.relabel g546 PortPilot.g78 ([1, 0, 4, 5, 6, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg78) (by decide)

theorem middle73 : PortOrder.Middle (edge g547) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g547) middle73grade 17 7 8 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (0,5,false,0), (11,5,true,0), (1,0,true,0), (4,1,true,0), (2,1,false,0), (3,2,false,0), (9,6,false,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g547) (edge g13) middle73grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg548 : Universal (edge g548) 11 :=
  LeafCertificates.relabel g548 PortBatch.g177 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg177) (by decide)

theorem boundg549 : Universal (edge g549) 10 :=
  LeafCertificates.relabel g549 PortBatch.g182 ([2, 1, 0, 9, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg182) (by decide)

theorem boundg550 : Universal (edge g550) 9 :=
  LeafCertificates.relabel g550 PortBatch.g195 ([1, 0, 4, 7, 8, 2, 5, 6, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg195) (by decide)

theorem middle74 : PortOrder.Middle (edge g551) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g551) middle74grade 15 6 7 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (0,4,false,0), (10,4,true,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (8,5,false,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g551) (edge g13) middle74grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg552 : Universal (edge g552) 10 :=
  LeafCertificates.relabel g552 g393 ([2, 0, 1, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg393) (by decide)

theorem boundg553 : Universal (edge g553) 9 :=
  LeafCertificates.relabel g553 PortBatch.g185 ([2, 1, 0, 8, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg185) (by decide)

theorem boundg556 : Universal (edge g556) 5 :=
  LeafCertificates.relabel g556 g310 ([4, 3, 0, 1, 2]).get false (by decide) (by decide) (by exact @boundg310) (by decide)

theorem boundg557 : Universal (edge g557) 4 :=
  LeafCertificates.relabel g557 g246 ([1, 2, 0, 3]).get true (by decide) (by decide) (by exact @boundg246) (by decide)

theorem boundg558 : Universal (edge g558) 11 :=
  combine_pieces g558 g382 g45 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg382) (by exact @boundg45) (by decide) (by decide)

theorem middle75 : PortOrder.Middle (edge g560) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g560) middle75grade 12 5 6 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,true,0), (6,1,true,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g560) (edge g13) middle75grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg561 : Universal (edge g561) 8 :=
  LeafCertificates.relabel g561 g244 ([2, 3, 4, 5, 6, 7, 1, 0]).get false (by decide) (by decide) (by exact @boundg244) (by decide)

theorem boundg562 : Universal (edge g562) 7 :=
  LeafCertificates.relabel g562 PortBatch.g103 ([6, 2, 3, 4, 5, 0, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg103) (by decide)

theorem boundg563 : Universal (edge g563) 7 :=
  LeafCertificates.relabel g563 PortBatch.g109 ([0, 1, 4, 5, 2, 3, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg109) (by decide)

theorem boundg564 : Universal (edge g564) 24 :=
  LeafCertificates.relabel g564 PortBatch.g216 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg216) (by decide)

theorem middle76 : PortOrder.Middle (edge g565) 23 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g565) middle76grade 23 8 12 {8}
    [(7,8,true,0), (10,8,false,0), (0,7,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (11,8,false,0), (13,7,true,0), (12,8,false,0), (14,0,false,0), (9,8,true,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g565) (edge g13) middle76grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg567 : Universal (edge g567) 16 :=
  LeafCertificates.relabel g567 PortBatch.g215 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg215) (by decide)

theorem middle77 : PortOrder.Middle (edge g569) 22 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g569) middle77grade 22 9 13 {7}
    [(6,7,false,0), (9,7,true,0), (0,6,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (8,7,false,0), (12,6,false,0), (13,0,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g569) (edge g13) middle77grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg570 : Universal (edge g570) 15 :=
  LeafCertificates.relabel g570 PortBatch.g134 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @PortBatch.boundg134) (by decide)

theorem middle78 : PortOrder.Middle (edge g573) 24 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g573) middle78grade 24 9 13 {1}
    [(0,1,false,0), (2,1,false,0), (8,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (13,8,true,0), (9,8,false,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (14,0,false,0), (7,1,true,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g573) (edge g13) middle78grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle79 : PortOrder.Middle (edge g575) 23 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g575) middle79grade 23 10 13 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (13,0,false,0), (3,2,true,0), (4,2,true,0), (8,7,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (5,2,false,0), (12,7,true,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g575) (edge g13) middle79grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle80 : PortOrder.Middle (edge g578) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g578) middle80grade 20 9 10 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (12,0,false,0), (3,2,true,0), (4,2,false,0), (7,6,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,6,true,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g578) (edge g13) middle80grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle81 : PortOrder.Middle (edge g581) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g581) middle81grade 18 8 9 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (11,0,false,0), (3,2,false,0), (6,5,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (10,5,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g581) (edge g13) middle81grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle82 : PortOrder.Middle (edge g584) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g584) middle82grade 16 7 8 {4}
    [(0,4,false,0), (5,4,false,0), (1,0,true,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (2,1,false,0), (3,2,false,0), (10,0,false,0), (9,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g584) (edge g13) middle82grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg590 : Universal (edge g590) 8 :=
  LeafCertificates.relabel g590 PortBatch.g304 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

theorem boundg591 : Universal (edge g591) 7 :=
  LeafCertificates.relabel g591 PortPilot.g28 ([1, 2, 3, 0, 5, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg28) (by decide)

theorem boundg593 : Universal (edge g593) 6 :=
  LeafCertificates.relabel g593 g253 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg253) (by decide)

theorem middle83 : PortOrder.Middle (edge g594) 21 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g594) middle83grade 21 8 11 {1}
    [(0,1,false,0), (2,1,false,0), (8,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (12,8,true,0), (9,8,false,0), (10,9,false,0), (11,9,false,0), (13,0,false,0), (7,1,true,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g594) (edge g13) middle83grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg596 : Universal (edge g596) 13 :=
  LeafCertificates.relabel g596 PortBatch.g330 ([2, 5, 6, 7, 8, 9, 1, 0, 10, 11, 4, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg330) (by decide)

theorem middle84 : PortOrder.Middle (edge g597) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g597) middle84grade 20 8 11 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (12,0,false,0), (3,2,true,0), (4,2,true,0), (8,7,false,0), (9,8,false,0), (10,8,false,0), (11,7,true,0), (5,2,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g597) (edge g13) middle84grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg599 : Universal (edge g599) 6 :=
  LeafCertificates.relabel g599 PortBatch.g245 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg601 : Universal (edge g601) 8 :=
  LeafCertificates.relabel g601 PortBatch.g331 ([2, 1, 0, 5, 6, 4, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg331) (by decide)

theorem middle85 : PortOrder.Middle (edge g602) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g602) middle85grade 18 8 9 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (11,0,false,0), (3,2,true,0), (4,2,false,0), (7,6,false,0), (8,7,false,0), (9,7,false,0), (10,6,true,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g602) (edge g13) middle85grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle86 : PortOrder.Middle (edge g605) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g605) middle86grade 16 7 8 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (10,0,false,0), (3,2,false,0), (6,5,false,0), (7,6,false,0), (8,6,false,0), (9,5,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g605) (edge g13) middle86grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle87 : PortOrder.Middle (edge g608) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g608) middle87grade 14 6 7 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (9,0,false,0), (5,4,false,0), (6,5,false,0), (7,5,false,0), (8,4,true,0), (3,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g608) (edge g13) middle87grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle88 : PortOrder.Middle (edge g611) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g611) middle88grade 12 5 6 {3}
    [(0,3,false,0), (4,3,false,0), (1,0,true,0), (5,4,false,0), (2,1,false,0), (6,4,false,0), (8,0,false,0), (7,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g611) (edge g13) middle88grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg612 : Universal (edge g612) 7 :=
  LeafCertificates.relabel g612 PortBatch.g257 ([6, 5, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg257) (by decide)

theorem boundg614 : Universal (edge g614) 6 :=
  LeafCertificates.relabel g614 PortBatch.g306 ([5, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

theorem boundg616 : Universal (edge g616) 7 :=
  combine_pieces g616 g92 g246 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inr 3]).get
    4 4 (by exact @boundg92) (by exact @boundg246) (by decide) (by decide)

theorem middle89 : PortOrder.Middle (edge g617) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g617) middle89grade 14 6 7 {4}
    [(0,4,false,0), (5,4,false,0), (1,0,true,0), (6,5,false,0), (7,5,false,0), (2,1,false,0), (3,2,false,0), (9,0,false,0), (8,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g617) (edge g13) middle89grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle90 : PortOrder.Middle (edge g620) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g620) middle90grade 16 7 8 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (10,0,false,0), (3,2,true,0), (6,5,false,0), (7,6,false,0), (8,6,false,0), (9,5,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g620) (edge g13) middle90grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg623 : Universal (edge g623) 12 :=
  LeafCertificates.relabel g623 PortBatch.g272 ([0, 6, 7, 8, 1, 2, 3, 4, 5, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg272) (by decide)

theorem middle91 : PortOrder.Middle (edge g624) 19 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g624) middle91grade 19 8 10 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (11,0,false,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,7,false,0), (9,7,false,0), (10,6,true,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g624) (edge g13) middle91grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg627 : Universal (edge g627) 12 :=
  LeafCertificates.relabel g627 PortBatch.g255 ([0, 6, 7, 8, 9, 1, 2, 3, 4, 5, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg255) (by decide)

theorem boundg628 : Universal (edge g628) 19 :=
  LeafCertificates.relabel g628 PortPilot.g92 ([0, 5, 6, 7, 8, 9, 10, 11, 1, 2, 3, 4, 12]).get false (by decide) (by decide) (by exact @PortPilot.boundg92) (by decide)

theorem middle92 : PortOrder.Middle (edge g629) 23 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g629) middle92grade 23 8 12 {9}
    [(8,9,true,0), (11,9,false,0), (0,8,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (12,9,false,0), (7,1,true,0), (13,9,false,0), (14,0,false,0), (10,9,true,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g629) (edge g13) middle92grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg633 : Universal (edge g633) 7 :=
  LeafCertificates.relabel g633 g290 ([0, 2, 6, 3, 4, 5, 1]).get true (by decide) (by decide) (by exact @boundg290) (by decide)

theorem middle93 : PortOrder.Middle (edge g635) 21 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g635) middle93grade 21 8 11 {8}
    [(7,8,true,0), (10,8,false,0), (11,8,false,0), (0,7,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (12,8,false,0), (6,1,true,0), (13,0,false,0), (5,2,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g635) (edge g13) middle93grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle94 : PortOrder.Middle (edge g638) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g638) middle94grade 19 8 9 {7}
    [(6,7,true,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (12,0,false,0), (5,1,true,0), (4,2,false,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g638) (edge g13) middle94grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg643 : Universal (edge g643) 10 :=
  LeafCertificates.relabel g643 PortBatch.g403 ([1, 0, 3, 2, 8, 5, 9, 4, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg403) (by decide)

theorem boundg644 : Universal (edge g644) 8 :=
  LeafCertificates.relabel g644 g370 ([1, 0, 4, 6, 7, 2, 5, 3]).get true (by decide) (by decide) (by exact @boundg370) (by decide)

theorem boundg646 : Universal (edge g646) 9 :=
  LeafCertificates.relabel g646 PortBatch.g410 ([0, 2, 1, 7, 4, 8, 3, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg410) (by decide)

theorem boundg647 : Universal (edge g647) 7 :=
  LeafCertificates.relabel g647 PortBatch.g941 ([1, 0, 6, 5, 3, 2, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg941) (by decide)

theorem middle95 : PortOrder.Middle (edge g648) 17 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g648) middle95grade 17 6 8 {6}
    [(5,6,true,0), (8,6,false,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (9,6,false,0), (4,1,true,0), (10,6,false,0), (11,0,false,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g648) (edge g13) middle95grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle96 : PortOrder.Middle (edge g654) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g654) middle96grade 20 8 10 {7}
    [(6,7,true,0), (9,7,false,0), (10,7,false,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (11,7,false,0), (5,1,true,0), (12,0,false,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g654) (edge g13) middle96grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle97 : PortOrder.Middle (edge g659) 22 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g659) middle97grade 22 9 13 {8}
    [(7,8,false,0), (10,8,true,0), (0,7,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (9,8,false,0), (6,1,false,0), (13,0,true,0), (11,8,true,0), (12,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g659) (edge g13) middle97grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle98 : PortOrder.Middle (edge g661) 23 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g661) middle98grade 23 8 12 {1}
    [(0,1,false,0), (2,1,false,0), (8,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (9,8,false,0), (10,9,true,0), (14,8,true,0), (11,9,false,0), (12,9,false,0), (13,9,false,0), (7,1,true,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g661) (edge g13) middle98grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg663 : Universal (edge g663) 16 :=
  LeafCertificates.relabel g663 PortBatch.g214 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg214) (by decide)

theorem middle99 : PortOrder.Middle (edge g664) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g664) middle99grade 22 9 11 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,false,0), (11,8,false,0), (0,7,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (13,7,true,0), (6,1,true,0), (12,8,false,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g664) (edge g13) middle99grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg667 : Universal (edge g667) 9 :=
  LeafCertificates.relabel g667 PortBatch.g114 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

theorem middle100 : PortOrder.Middle (edge g668) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g668) middle100grade 19 8 9 {7}
    [(6,7,true,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (12,6,true,0), (5,1,true,0), (4,2,false,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g668) (edge g13) middle100grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg669 : Universal (edge g669) 12 :=
  LeafCertificates.relabel g669 PortBatch.g219 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @PortBatch.boundg219) (by decide)

theorem boundg673 : Universal (edge g673) 11 :=
  LeafCertificates.relabel g673 PortBatch.g222 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg222) (by decide)

theorem boundg674 : Universal (edge g674) 9 :=
  LeafCertificates.relabel g674 PortBatch.g233 ([1, 0, 4, 6, 7, 2, 5, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg233) (by decide)

theorem boundg675 : Universal (edge g675) 24 :=
  LeafCertificates.relabel g675 PortBatch.g238 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg238) (by decide)

theorem middle101 : PortOrder.Middle (edge g677) 23 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g677) middle101grade 23 10 14 {2}
    [(1,2,false,0), (5,2,true,0), (3,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (4,2,false,0), (13,7,false,0), (14,0,true,0), (11,8,true,0), (12,8,true,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g677) (edge g13) middle101grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg678 : Universal (edge g678) 13 :=
  combine_pieces g678 g338 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg338) (by exact @boundg24) (by decide) (by decide)

theorem boundg679 : Universal (edge g679) 16 :=
  LeafCertificates.relabel g679 PortBatch.g236 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg236) (by decide)

theorem middle102 : PortOrder.Middle (edge g686) 23 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g686) middle102grade 23 10 14 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (0,1,true,0), (8,0,false,0), (9,8,true,0), (10,9,false,0), (11,9,false,0), (7,1,false,0), (14,8,false,0), (5,2,true,0), (12,9,true,0), (13,9,true,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g686) (edge g13) middle102grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
