import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x02
import Sumner_PendantPiecesLayer01x03
import Sumner_PendantPiecesLayer01x06
import Sumner_PendantPiecesLayer01x09
import Sumner_PendantPiecesLayer01x11
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer01x14
import Sumner_PendantPiecesLayer01x15
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer02x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem middle48 : PortOrder.Middle (edge g740) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g740) middle48grade 16 6 8 {0}
    [(1,0,true,0), (3,0,true,0), (7,0,true,0), (8,0,true,0), (2,1,true,0), (5,3,false,0), (6,3,false,0), (9,0,true,0), (4,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g740) (edge g19) middle48grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g744p0 : Rule (edge g744) :=
  labelled_rule g744 g14 g742 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg14) (by exact @boundg742) (by decide) (by decide)

theorem middle49 : PortOrder.Middle (edge g745) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g745) middle49grade 14 6 7 {0}
    [(1,0,true,0), (2,0,true,0), (6,0,true,0), (7,0,true,0), (4,2,false,0), (5,2,false,0), (8,0,true,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g745) (edge g19) middle49grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g745p0 : Rule (edge g745) :=
  labelled_rule g745 g14 g746 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg14) (by exact @boundg746) (by decide) (by decide)

theorem boundg747 : Universal (edge g747) 8 :=
  LeafCertificates.relabel g747 g53 ([0, 1, 5, 6, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg53) (by decide)

theorem fixed226798825v0on0e0 : Universal (edge g753) 28 := by
  intro V _ R ht size
  exact rootfixed226798825v0on0e0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem fixed226798825v0on1e0 : Universal (edge g754) 30 := by
  intro V _ R ht size
  exact rootfixed226798825v0on1e0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem fixed226798825v0on2e0 : Universal (edge g755) 32 := by
  intro V _ R ht size
  exact rootfixed226798825v0on2e0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem fixed226798825v0on3e0 : Universal (edge g756) 34 := by
  intro V _ R ht size
  exact rootfixed226798825v0on3e0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

def g761p1 : Rule (edge g761) :=
  labelled_rule g761 g55 g98 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1]).get
    2 5 (by exact @boundg55) (by exact @boundg98) (by decide) (by decide)

theorem boundg768 : Universal (edge g768) 7 :=
  LeafCertificates.relabel g768 g699 ([3, 0, 1, 2, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg699) (by decide)

def g770p1 : Rule (edge g770) :=
  labelled_rule g770 g22 g45 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2]).get
    3 4 (by exact @boundg22) (by exact @boundg45) (by decide) (by decide)

def g773p1 : Rule (edge g773) :=
  labelled_rule g773 g774 g98 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2]).get
    3 5 (by exact @boundg774) (by exact @boundg98) (by decide) (by decide)

def g778p1 : Rule (edge g778) :=
  labelled_rule g778 g774 g45 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2]).get
    3 4 (by exact @boundg774) (by exact @boundg45) (by decide) (by decide)

theorem boundg779 : Universal (edge g779) 9 :=
  LeafCertificates.relabel g779 g133 ([2, 3, 4, 5, 6, 0, 1]).get true (by decide) (by decide) (by exact @boundg133) (by decide)

theorem middle50 : PortOrder.Middle (edge g780) 21 9 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g780) middle50grade 21 9 14 {7}
    [(0,7,false,0), (8,7,true,0), (11,7,false,0), (12,7,false,0), (1,0,true,0), (2,1,true,0), (3,1,true,0), (6,1,false,0), (13,0,true,0), (4,1,true,0), (5,1,true,0), (9,7,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g780) (edge g19) middle50grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 14 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg782 : Universal (edge g782) 9 :=
  LeafCertificates.relabel g782 g66 ([1, 2, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @boundg66) (by decide)

theorem middle51 : PortOrder.Middle (edge g783) 18 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g783) middle51grade 18 8 12 {7}
    [(0,7,false,0), (10,7,false,0), (11,7,false,0), (1,0,true,0), (2,1,true,0), (3,1,true,0), (6,1,false,0), (12,0,true,0), (4,1,true,0), (5,1,true,0), (8,7,true,0), (9,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g783) (edge g19) middle51grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 12 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle52 : PortOrder.Middle (edge g788) 15 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g788) middle52grade 15 7 9 {1}
    [(0,1,false,0), (2,1,true,0), (6,0,true,0), (8,6,false,0), (9,6,false,0), (5,1,false,0), (10,0,true,0), (3,1,true,0), (4,1,true,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g788) (edge g19) middle52grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 9 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg790 : Universal (edge g790) 5 :=
  LeafCertificates.relabel g790 g361 ([1, 2, 0, 3, 4]).get true (by decide) (by decide) (by exact @boundg361) (by decide)

def g792p1 : Rule (edge g792) :=
  labelled_rule g792 g774 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2]).get
    3 3 (by exact @boundg774) (by exact @boundg22) (by decide) (by decide)

theorem middle53 : PortOrder.Middle (edge g794) 14 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g794) middle53grade 14 6 8 {1}
    [(0,1,false,0), (4,1,false,0), (5,0,true,0), (7,5,false,0), (8,5,false,0), (9,0,true,0), (2,1,true,0), (3,1,true,0), (6,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g794) (edge g19) middle53grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg796 : Universal (edge g796) 8 :=
  LeafCertificates.relabel g796 g518 ([0, 4, 6, 7, 5, 2, 3, 1]).get false (by decide) (by decide) (by exact @boundg518) (by decide)

theorem middle54 : PortOrder.Middle (edge g798) 12 4 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g798) middle54grade 12 4 6 {4}
    [(0,4,true,0), (6,4,true,0), (1,0,false,0), (3,1,true,0), (8,0,false,0), (7,4,true,0), (2,1,false,0), (5,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g798) (edge g19) middle54grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g797p4 : Rule (edge g797) :=
  labelled_rule g797 g801 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg801) (by exact @boundg19) (by decide) (by decide)

def g797p8 : Rule (edge g797) :=
  labelled_rule g797 g802 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ())]).get
    11 0 (by exact @boundg802) (by exact @boundg14) (by decide) (by decide)

theorem boundg806 : Universal (edge g806) 4 :=
  LeafCertificates.relabel g806 g49 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @boundg49) (by decide)

theorem boundg817 : Universal (edge g817) 9 :=
  combine_pieces g817 g818 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6]).get
    9 2 (by exact @boundg818) (by exact @boundg55) (by decide) (by decide)

theorem boundg826 : Universal (edge g826) 6 :=
  LeafCertificates.relabel g826 g143 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @boundg143) (by decide)

theorem middle55 : PortOrder.Middle (edge g827) 29 14 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g827) middle55grade 29 14 15 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,7,true,0), (12,7,false,0), (13,7,false,0), (1,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,1,true,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g827) (edge g19) middle55grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle56 : PortOrder.Middle (edge g832) 25 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g832) middle56grade 25 11 14 {6}
    [(0,6,false,0), (7,6,true,0), (8,6,true,0), (11,6,false,0), (12,6,false,0), (1,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,1,false,0), (9,6,true,0), (10,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g832) (edge g19) middle56grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg838 : Universal (edge g838) 11 :=
  combine_pieces g838 g839 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg839) (by exact @boundg55) (by decide) (by decide)

theorem middle57 : PortOrder.Middle (edge g841) 20 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g841) middle57grade 20 9 12 {5}
    [(0,5,false,0), (6,5,true,0), (9,5,false,0), (10,5,false,0), (1,0,true,0), (11,0,true,0), (4,1,false,0), (12,0,true,0), (13,0,true,0), (2,1,true,0), (3,1,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g841) (edge g19) middle57grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg844 : Universal (edge g844) 7 :=
  LeafCertificates.relabel g844 g722 ([0, 2, 3, 1, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg722) (by decide)

theorem middle58 : PortOrder.Middle (edge g845) 18 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g845) middle58grade 18 8 11 {4}
    [(0,4,false,0), (8,4,false,0), (9,4,false,0), (1,0,true,0), (10,0,true,0), (3,1,false,0), (11,0,true,0), (12,0,true,0), (5,4,true,0), (2,1,true,0), (6,4,true,0), (7,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g845) (edge g19) middle58grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 11 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg849 : Universal (edge g849) 10 :=
  LeafCertificates.relabel g849 g657 ([0, 1, 4, 3, 2, 5, 6]).get false (by decide) (by decide) (by exact @boundg657) (by decide)

theorem boundg853 : Universal (edge g853) 8 :=
  LeafCertificates.relabel g853 g642 ([0, 1, 3, 2, 4, 5]).get false (by decide) (by decide) (by exact @boundg642) (by decide)

theorem boundg868 : Universal (edge g868) 4 :=
  LeafCertificates.relabel g868 g523 ([0, 2, 3, 1]).get false (by decide) (by decide) (by exact @boundg523) (by decide)

theorem middle59 : PortOrder.Middle (edge g869) 23 10 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g869) middle59grade 23 10 15 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (1,0,true,0), (5,1,false,0), (6,1,false,0), (12,7,false,0), (13,7,false,0), (14,0,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g869) (edge g19) middle59grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 15 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle60 : PortOrder.Middle (edge g876) 18 5 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g876) middle60grade 18 5 9 {6}
    [(0,6,true,0), (10,6,true,0), (1,0,false,0), (4,1,true,0), (5,1,true,0), (7,6,false,0), (8,6,false,0), (12,0,false,0), (9,6,false,0), (2,1,false,0), (3,1,false,0), (11,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g876) (edge g19) middle60grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle61 : PortOrder.Middle (edge g882) 15 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g882) middle61grade 15 5 7 {5}
    [(0,5,true,0), (8,5,true,0), (1,0,false,0), (3,1,true,0), (4,1,true,0), (9,5,true,0), (10,0,false,0), (6,5,false,0), (7,5,false,0), (2,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g882) (edge g19) middle61grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle62 : PortOrder.Middle (edge g886) 14 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g886) middle62grade 14 5 7 {4}
    [(0,4,true,0), (7,4,true,0), (1,0,false,0), (2,1,true,0), (3,1,true,0), (9,0,false,0), (8,4,true,0), (5,4,false,0), (6,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g886) (edge g19) middle62grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg889 : Universal (edge g889) 8 :=
  combine_pieces g889 g890 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4]).get
    8 2 (by exact @boundg890) (by exact @boundg55) (by decide) (by decide)

theorem middle63 : PortOrder.Middle (edge g893) 25 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g893) middle63grade 25 11 15 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (12,7,false,0), (13,7,false,0), (1,0,true,0), (5,1,false,0), (6,1,false,0), (14,0,true,0), (15,0,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g893) (edge g19) middle63grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 15 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle64 : PortOrder.Middle (edge g896) 22 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g896) middle64grade 22 10 13 {6}
    [(0,6,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,6,false,0), (1,0,true,0), (4,1,false,0), (5,1,false,0), (13,0,true,0), (14,0,true,0), (12,6,false,0), (2,1,true,0), (3,1,true,0), (10,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g896) (edge g19) middle64grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle65 : PortOrder.Middle (edge g901) 18 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g901) middle65grade 18 8 11 {5}
    [(0,5,false,0), (9,5,false,0), (10,5,false,0), (1,0,true,0), (3,1,false,0), (4,1,false,0), (11,0,true,0), (12,0,true,0), (6,5,true,0), (7,5,true,0), (2,1,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g901) (edge g19) middle65grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 11 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle66 : PortOrder.Middle (edge g907) 27 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g907) middle66grade 27 12 15 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (12,7,false,0), (13,7,false,0), (1,0,true,0), (14,0,true,0), (15,0,true,0), (5,1,false,0), (6,1,false,0), (16,0,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g907) (edge g19) middle66grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle67 : PortOrder.Middle (edge g910) 24 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g910) middle67grade 24 10 14 {6}
    [(0,6,false,0), (7,6,true,0), (8,6,true,0), (11,6,false,0), (1,0,true,0), (13,0,true,0), (14,0,true,0), (4,1,false,0), (5,1,false,0), (15,0,true,0), (12,6,false,0), (2,1,true,0), (3,1,true,0), (9,6,true,0), (10,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g910) (edge g19) middle67grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle68 : PortOrder.Middle (edge g913) 22 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g913) middle68grade 22 10 13 {5}
    [(0,5,false,0), (6,5,true,0), (10,5,false,0), (11,5,false,0), (1,0,true,0), (12,0,true,0), (3,1,false,0), (4,1,false,0), (13,0,true,0), (14,0,true,0), (7,5,true,0), (8,5,true,0), (2,1,true,0), (9,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g913) (edge g19) middle68grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle69 : PortOrder.Middle (edge g916) 21 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g916) middle69grade 21 9 12 {4}
    [(0,4,false,0), (9,4,false,0), (10,4,false,0), (1,0,true,0), (11,0,true,0), (12,0,true,0), (2,1,false,0), (3,1,false,0), (13,0,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (8,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g916) (edge g19) middle69grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg919 : Universal (edge g919) 12 :=
  combine_pieces g919 g920 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6]).get
    12 2 (by exact @boundg920) (by exact @boundg55) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
