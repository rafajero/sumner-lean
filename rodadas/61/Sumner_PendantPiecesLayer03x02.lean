import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x02
import Sumner_PendantPiecesLayer01x03
import Sumner_PendantPiecesLayer01x06
import Sumner_PendantPiecesLayer01x07
import Sumner_PendantPiecesLayer01x08
import Sumner_PendantPiecesLayer01x09
import Sumner_PendantPiecesLayer01x10
import Sumner_PendantPiecesLayer01x11
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer02x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem middle16 : PortOrder.Middle (edge g381) 13 3 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g381) middle16grade 13 3 6 {1}
    [(0,1,true,0), (5,0,false,0), (9,5,true,0), (3,1,true,0), (4,1,true,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (2,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g381) (edge g19) middle16grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g381p0 : Rule (edge g381) :=
  labelled_rule g381 g382 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg382) (by exact @boundg14) (by decide) (by decide)

theorem boundg383 : Universal (edge g383) 7 :=
  LeafCertificates.relabel g383 g36 ([2, 1, 0, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg36) (by decide)

theorem middle17 : PortOrder.Middle (edge g399) 16 4 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g399) middle17grade 16 4 8 {1}
    [(0,1,true,0), (3,1,true,0), (6,0,false,0), (10,6,true,0), (4,1,true,0), (5,1,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (2,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g399) (edge g19) middle17grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg400 : Universal (edge g400) 9 :=
  combine_pieces g400 g142 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 3 (by exact @boundg142) (by exact @boundg22) (by decide) (by decide)

theorem middle18 : PortOrder.Middle (edge g402) 15 4 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g402) middle18grade 15 4 7 {1}
    [(0,1,true,0), (2,1,true,0), (5,0,false,0), (9,5,true,0), (3,1,true,0), (4,1,true,0), (6,5,false,0), (7,5,false,0), (8,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g402) (edge g19) middle18grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg404 : Universal (edge g404) 8 :=
  LeafCertificates.relabel g404 g44 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg44) (by decide)

theorem middle19 : PortOrder.Middle (edge g418) 17 5 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g418) middle19grade 17 5 8 {1}
    [(0,1,true,0), (6,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,1,false,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g418) (edge g19) middle19grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle20 : PortOrder.Middle (edge g445) 16 4 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g445) middle20grade 16 4 8 {6}
    [(0,6,true,0), (1,0,false,0), (2,1,true,0), (3,1,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (10,6,false,0), (4,1,false,0), (5,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g445) (edge g19) middle20grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle21 : PortOrder.Middle (edge g448) 15 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g448) middle21grade 15 5 7 {5}
    [(0,5,true,0), (6,5,true,0), (1,0,false,0), (2,1,true,0), (3,1,true,0), (7,5,true,0), (8,5,true,0), (9,5,false,0), (4,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g448) (edge g19) middle21grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g454p4 : Rule (edge g454) :=
  labelled_rule g454 g19 g455 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg19) (by exact @boundg455) (by decide) (by decide)

theorem middle22 : PortOrder.Middle (edge g473) 16 4 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g473) middle22grade 16 4 8 {1}
    [(0,1,true,0), (6,0,false,0), (7,6,true,0), (8,6,true,0), (2,1,true,0), (3,1,true,0), (4,1,false,0), (5,1,false,0), (9,6,false,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g473) (edge g19) middle22grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg500 : Universal (edge g500) 8 :=
  combine_pieces g500 g501 g55 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 2 (by exact @boundg501) (by exact @boundg55) (by decide) (by decide)

theorem boundg503 : Universal (edge g503) 5 :=
  LeafCertificates.relabel g503 g453 ([0, 3, 1, 2]).get true (by decide) (by decide) (by exact @boundg453) (by decide)

theorem middle23 : PortOrder.Middle (edge g517) 15 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g517) middle23grade 15 5 7 {2}
    [(1,2,true,0), (5,2,true,0), (0,1,false,0), (7,0,true,0), (9,7,true,0), (10,7,true,0), (6,2,true,0), (3,2,false,0), (8,7,false,0), (4,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g517) (edge g19) middle23grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g517p2 : Rule (edge g517) :=
  labelled_rule g517 g55 g518 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 8 (by exact @boundg55) (by exact @boundg518) (by decide) (by decide)

def g517p0 : Rule (edge g517) :=
  labelled_rule g517 g14 g520 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg14) (by exact @boundg520) (by decide) (by decide)

def g522p2 : Rule (edge g522) :=
  labelled_rule g522 g55 g523 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3)]).get
    2 4 (by exact @boundg55) (by exact @boundg523) (by decide) (by decide)

def g522p3 : Rule (edge g522) :=
  labelled_rule g522 g14 g524 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg14) (by exact @boundg524) (by decide) (by decide)

theorem middle24 : PortOrder.Middle (edge g532) 18 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g532) middle24grade 18 6 9 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,true,0), (9,7,true,0), (10,7,true,0), (5,2,true,0), (6,2,true,0), (8,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g532) (edge g19) middle24grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg533 : Universal (edge g533) 10 :=
  combine_pieces g533 g534 g45 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 4 (by exact @boundg534) (by exact @boundg45) (by decide) (by decide)

theorem middle25 : PortOrder.Middle (edge g546) 20 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g546) middle25grade 20 7 10 {0}
    [(2,0,true,0), (3,0,true,0), (4,0,true,0), (9,0,true,0), (1,2,false,0), (5,1,true,0), (7,5,true,0), (8,5,true,0), (10,0,true,0), (11,0,true,0), (6,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g546) (edge g19) middle25grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg547 : Universal (edge g547) 11 :=
  combine_pieces g547 g534 g98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 2, .inr 3, .inr 4]).get
    7 5 (by exact @boundg534) (by exact @boundg98) (by decide) (by decide)

theorem middle26 : PortOrder.Middle (edge g561) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g561) middle26grade 15 6 7 {0}
    [(3,0,true,0), (4,0,true,0), (5,0,true,0), (9,0,true,0), (2,3,false,0), (1,2,true,0), (8,1,false,0), (6,2,false,0), (7,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g561) (edge g19) middle26grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g561p0 : Rule (edge g561) :=
  labelled_rule g561 g14 g562 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg14) (by exact @boundg562) (by decide) (by decide)

theorem boundg564 : Universal (edge g564) 5 :=
  LeafCertificates.relabel g564 g50 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg50) (by decide)

def g561p2 : Rule (edge g561) :=
  labelled_rule g561 g55 g565 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6)]).get
    2 8 (by exact @boundg55) (by exact @boundg565) (by decide) (by decide)

theorem middle27 : PortOrder.Middle (edge g569) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g569) middle27grade 30 12 16 {0}
    [(3,0,true,0), (4,0,true,0), (5,0,true,0), (14,0,true,0), (15,0,true,0), (2,3,false,0), (1,2,true,0), (8,1,false,0), (9,8,true,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (13,9,false,0), (6,2,false,0), (7,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g569) (edge g19) middle27grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle28 : PortOrder.Middle (edge g573) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g573) middle28grade 17 7 8 {1}
    [(0,1,false,0), (4,0,true,0), (5,4,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (9,5,true,0), (2,1,true,0), (3,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g573) (edge g19) middle28grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g572p5 : Rule (edge g572) :=
  labelled_rule g572 g574 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg574) (by exact @boundg14) (by decide) (by decide)

theorem growfixed213639142v3on3e0 : PortOrder.Middle (edge g578) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g578) growfixed213639142v3on3e0grade 32 12 17 {0}
    [(3,0,true,0), (4,0,true,0), (5,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (2,3,false,0), (1,2,true,0), (8,1,false,0), (9,8,true,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (13,9,false,0), (6,2,false,0), (7,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g578) (edge g19) growfixed213639142v3on3e0grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle29 : PortOrder.Middle (edge g581) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g581) middle29grade 17 7 8 {0}
    [(2,0,true,0), (3,0,true,0), (4,0,true,0), (7,0,true,0), (8,0,true,0), (9,0,true,0), (1,2,false,0), (5,1,false,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g581) (edge g19) middle29grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg585 : Universal (edge g585) 4 :=
  LeafCertificates.relabel g585 g37 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg37) (by decide)

theorem middle30 : PortOrder.Middle (edge g589) 18 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g589) middle30grade 18 7 9 {0}
    [(3,0,true,0), (4,0,true,0), (5,0,true,0), (8,0,true,0), (9,0,true,0), (2,3,false,0), (1,2,true,0), (10,0,true,0), (6,2,false,0), (7,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g589) (edge g19) middle30grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle31 : PortOrder.Middle (edge g594) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g594) middle31grade 20 9 10 {0}
    [(3,0,true,0), (4,0,true,0), (5,0,true,0), (9,0,true,0), (10,0,true,0), (11,0,true,0), (2,3,false,0), (1,2,true,0), (8,1,false,0), (6,2,false,0), (7,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g594) (edge g19) middle31grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem growfixed213639142v3on4e0 : PortOrder.Middle (edge g597) 34 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g597) growfixed213639142v3on4e0grade 34 13 17 {0}
    [(3,0,true,0), (4,0,true,0), (5,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (17,0,true,0), (2,3,false,0), (1,2,true,0), (6,2,false,0), (8,1,false,0), (9,8,true,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (13,9,false,0), (7,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g597) (edge g19) growfixed213639142v3on4e0grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 17 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle32 : PortOrder.Middle (edge g600) 19 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g600) middle32grade 19 7 9 {0}
    [(2,0,true,0), (3,0,true,0), (4,0,true,0), (7,0,true,0), (8,0,true,0), (9,0,true,0), (10,0,true,0), (1,2,false,0), (5,1,false,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g600) (edge g19) middle32grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle33 : PortOrder.Middle (edge g606) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g606) middle33grade 20 8 10 {0}
    [(3,0,true,0), (4,0,true,0), (5,0,true,0), (8,0,true,0), (9,0,true,0), (10,0,true,0), (2,3,false,0), (1,2,true,0), (11,0,true,0), (6,2,false,0), (7,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g606) (edge g19) middle33grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem fixed224216168v1on0e0 : Universal (edge g612) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g612) 26 _ R ht size
  intro U _ R ht size
  exact rootfixed224216168v1on0e0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem boundg614 : Universal (edge g614) 13 :=
  combine_pieces g614 g611 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    13 1 (by exact @boundg611) (by exact @boundg19) (by decide) (by decide)

theorem boundg616 : Universal (edge g616) 13 :=
  combine_pieces g616 g611 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    13 2 (by exact @boundg611) (by exact @boundg55) (by decide) (by decide)

theorem middle34 : PortOrder.Middle (edge g619) 13 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g619) middle34grade 13 6 7 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (0,1,true,0), (7,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g619) (edge g19) middle34grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 7 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g619p2 : Rule (edge g619) :=
  labelled_rule g619 g620 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg620) (by exact @boundg14) (by decide) (by decide)

theorem boundg621 : Universal (edge g621) 8 :=
  LeafCertificates.relabel g621 g565 ([1, 0, 2, 3, 4, 6, 5]).get true (by decide) (by decide) (by exact @boundg565) (by decide)

theorem fixed224216634v1in0e0 : Universal (edge g622) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g622) 26 _ R ht size
  intro U _ R ht size
  exact rootfixed224216634v1in0e0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

def g631p0 : Rule (edge g631) :=
  labelled_rule g631 g14 g632 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg14) (by exact @boundg632) (by decide) (by decide)

def g636p0 : Rule (edge g636) :=
  labelled_rule g636 g14 g637 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg14) (by exact @boundg637) (by decide) (by decide)

def g636p2 : Rule (edge g636) :=
  labelled_rule g636 g638 g45 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4]).get
    5 4 (by exact @boundg638) (by exact @boundg45) (by decide) (by decide)

def g641p2 : Rule (edge g641) :=
  labelled_rule g641 g642 g45 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg642) (by exact @boundg45) (by decide) (by decide)

theorem middle35 : PortOrder.Middle (edge g644) 15 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g644) middle35grade 15 7 8 {0}
    [(1,0,true,0), (2,0,true,0), (8,0,true,0), (9,0,true,0), (6,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g644) (edge g19) middle35grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g648p1 : Rule (edge g648) :=
  labelled_rule g648 g37 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2]).get
    4 3 (by exact @boundg37) (by exact @boundg22) (by decide) (by decide)

def g644p2 : Rule (edge g644) :=
  labelled_rule g644 g642 g22 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg642) (by exact @boundg22) (by decide) (by decide)

theorem middle36 : PortOrder.Middle (edge g649) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g649) middle36grade 14 6 7 {0}
    [(1,0,true,0), (2,0,true,0), (7,0,true,0), (8,0,true,0), (5,1,false,0), (3,2,true,0), (4,2,true,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g649) (edge g19) middle36grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg650 : Universal (edge g650) 8 :=
  combine_pieces g650 g37 g646 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 5 (by exact @boundg37) (by exact @boundg646) (by decide) (by decide)

theorem boundg651 : Universal (edge g651) 8 :=
  combine_pieces g651 g652 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5]).get
    8 1 (by exact @boundg652) (by exact @boundg19) (by decide) (by decide)

theorem middle37 : PortOrder.Middle (edge g653) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g653) middle37grade 12 5 6 {0}
    [(1,0,true,0), (2,0,true,0), (6,0,true,0), (7,0,true,0), (4,1,false,0), (3,2,true,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g653) (edge g19) middle37grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg654 : Universal (edge g654) 7 :=
  combine_pieces g654 g655 g523 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inr 2, .inr 3]).get
    3 4 (by exact @boundg655) (by exact @boundg523) (by decide) (by decide)

theorem boundg656 : Universal (edge g656) 7 :=
  combine_pieces g656 g63 g19 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4]).get
    7 1 (by exact @boundg63) (by exact @boundg19) (by decide) (by decide)

def g653p3 : Rule (edge g653) :=
  labelled_rule g653 g657 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 0 (by exact @boundg657) (by exact @boundg14) (by decide) (by decide)

def g660p0 : Rule (edge g660) :=
  labelled_rule g660 g55 g45 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg55) (by exact @boundg45) (by decide) (by decide)

def g663p1 : Rule (edge g663) :=
  labelled_rule g663 g19 g106 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg19) (by exact @boundg106) (by decide) (by decide)

def g669p1 : Rule (edge g669) :=
  labelled_rule g669 g19 g98 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg19) (by exact @boundg98) (by decide) (by decide)

def g671p1 : Rule (edge g671) :=
  labelled_rule g671 g22 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2]).get
    3 3 (by exact @boundg22) (by exact @boundg22) (by decide) (by decide)

def g674p1 : Rule (edge g674) :=
  labelled_rule g674 g675 g106 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1]).get
    2 6 (by exact @boundg675) (by exact @boundg106) (by decide) (by decide)

def g679p1 : Rule (edge g679) :=
  labelled_rule g679 g675 g98 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1]).get
    2 5 (by exact @boundg675) (by exact @boundg98) (by decide) (by decide)

theorem middle38 : PortOrder.Middle (edge g681) 22 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g681) middle38grade 22 10 14 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (7,0,true,0), (8,7,true,0), (9,7,true,0), (11,7,false,0), (12,7,false,0), (13,0,true,0), (5,1,true,0), (6,1,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g681) (edge g19) middle38grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 14 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg683 : Universal (edge g683) 9 :=
  LeafCertificates.relabel g683 g357 ([2, 3, 4, 5, 0, 6, 1]).get true (by decide) (by decide) (by exact @boundg357) (by decide)

theorem middle39 : PortOrder.Middle (edge g684) 19 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g684) middle39grade 19 9 12 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (7,0,true,0), (10,7,false,0), (11,7,false,0), (4,1,true,0), (5,1,true,0), (12,0,true,0), (6,1,true,0), (8,7,true,0), (9,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g684) (edge g19) middle39grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 12 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg689 : Universal (edge g689) 8 :=
  LeafCertificates.relabel g689 g524 ([1, 2, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @boundg524) (by decide)

def g692p1 : Rule (edge g692) :=
  labelled_rule g692 g37 g106 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2]).get
    4 6 (by exact @boundg37) (by exact @boundg106) (by decide) (by decide)

theorem middle40 : PortOrder.Middle (edge g694) 26 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g694) middle40grade 26 12 15 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,1,true,0), (6,1,true,0), (7,1,true,0), (8,0,true,0), (12,8,false,0), (13,8,false,0), (14,0,true,0), (15,0,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g694) (edge g19) middle40grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle41 : PortOrder.Middle (edge g697) 23 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g697) middle41grade 23 11 13 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,1,true,0), (6,1,true,0), (8,0,true,0), (11,8,false,0), (12,8,false,0), (13,0,true,0), (14,0,true,0), (7,1,true,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g697) (edge g19) middle41grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g700p0 : Rule (edge g700) :=
  labelled_rule g700 g14 g699 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg14) (by exact @boundg699) (by decide) (by decide)

theorem boundg701 : Universal (edge g701) 5 :=
  combine_pieces g701 g37 g55 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2]).get
    4 2 (by exact @boundg37) (by exact @boundg55) (by decide) (by decide)

theorem middle42 : PortOrder.Middle (edge g708) 29 14 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g708) middle42grade 29 14 15 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,1,true,0), (6,1,true,0), (7,1,true,0), (8,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (12,8,false,0), (13,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g708) (edge g19) middle42grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle43 : PortOrder.Middle (edge g713) 26 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g713) middle43grade 26 12 14 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,1,true,0), (6,1,true,0), (8,0,true,0), (13,0,true,0), (14,0,true,0), (11,8,false,0), (12,8,false,0), (15,0,true,0), (7,1,true,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g713) (edge g19) middle43grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g716p0 : Rule (edge g716) :=
  labelled_rule g716 g14 g715 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg14) (by exact @boundg715) (by decide) (by decide)

theorem middle44 : PortOrder.Middle (edge g720) 22 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g720) middle44grade 22 10 12 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (7,0,true,0), (11,0,true,0), (12,0,true,0), (9,7,false,0), (10,7,false,0), (13,0,true,0), (5,1,true,0), (6,1,true,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g720) (edge g19) middle44grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle45 : PortOrder.Middle (edge g726) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g726) middle45grade 21 9 11 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (6,0,true,0), (10,0,true,0), (11,0,true,0), (12,0,true,0), (8,6,false,0), (9,6,false,0), (4,1,true,0), (5,1,true,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g726) (edge g19) middle45grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg727 : Universal (edge g727) 12 :=
  combine_pieces g727 g48 g722 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 7 (by exact @boundg48) (by exact @boundg722) (by decide) (by decide)

theorem middle46 : PortOrder.Middle (edge g731) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g731) middle46grade 20 8 10 {0}
    [(1,0,true,0), (5,0,true,0), (9,0,true,0), (10,0,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (7,5,false,0), (8,5,false,0), (11,0,true,0), (6,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g731) (edge g19) middle46grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg735 : Universal (edge g735) 7 :=
  LeafCertificates.relabel g735 g455 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg455) (by decide)

theorem middle47 : PortOrder.Middle (edge g736) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g736) middle47grade 17 7 9 {1}
    [(0,1,false,0), (4,0,true,0), (8,0,true,0), (9,0,true,0), (10,0,true,0), (6,4,false,0), (7,4,false,0), (2,1,true,0), (3,1,true,0), (5,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g736) (edge g19) middle47grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg737 : Universal (edge g737) 10 :=
  combine_pieces g737 g37 g722 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    4 7 (by exact @boundg37) (by exact @boundg722) (by decide) (by decide)

theorem boundg738 : Universal (edge g738) 10 :=
  combine_pieces g738 g739 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6]).get
    10 2 (by exact @boundg739) (by exact @boundg55) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
