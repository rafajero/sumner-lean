import Sumner_LeafCertificates
import Sumner_PureSites03
import Sumner_PureSitesLayer01x10
import Sumner_PureSitesLayer01x11
import Sumner_PureSitesLayer01x12
import Sumner_PureSitesLayer01x13
import Sumner_PureSitesLayer01x14
import Sumner_PureSitesLayer01x15
import Sumner_PureSitesLayer01x16

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg1655 : Universal (edge g1655) 16 :=
  LeafCertificates.relabel g1655 PortBatch.g581 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg581) (by decide)

theorem middle244 : PortOrder.Middle (edge g1658) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1658) middle244grade 20 9 10 {3}
    [(2,3,false,0), (4,3,true,0), (1,2,false,0), (0,1,false,0), (6,0,true,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (11,8,true,0), (10,9,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1658) (edge g13) middle244grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle245 : PortOrder.Middle (edge g1664) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1664) middle245grade 24 11 13 {3}
    [(2,3,false,0), (4,3,true,0), (1,2,false,0), (0,1,false,0), (6,0,true,0), (9,0,true,0), (7,6,false,0), (10,9,false,0), (8,7,true,0), (11,10,true,0), (13,10,true,0), (12,11,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1664) (edge g13) middle245grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle246 : PortOrder.Middle (edge g1668) 27 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1668) middle246grade 27 11 14 {3}
    [(2,3,false,0), (1,2,false,0), (0,1,false,0), (6,0,true,0), (10,0,true,0), (7,6,false,0), (11,10,false,0), (8,7,true,0), (9,7,true,0), (12,11,true,0), (14,11,true,0), (13,12,true,0), (4,3,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1668) (edge g13) middle246grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1670 : Universal (edge g1670) 11 :=
  LeafCertificates.relabel g1670 PortBatch.g580 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg580) (by decide)

theorem boundg1672 : Universal (edge g1672) 16 :=
  LeafCertificates.relabel g1672 PortBatch.g582 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg582) (by decide)

theorem middle247 : PortOrder.Middle (edge g1674) 26 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1674) middle247grade 26 10 13 {3}
    [(2,3,false,0), (1,2,false,0), (0,1,false,0), (6,0,true,0), (10,0,true,0), (7,6,false,0), (11,10,false,0), (8,7,true,0), (12,11,true,0), (14,11,true,0), (13,12,true,0), (9,8,false,0), (4,3,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1674) (edge g13) middle247grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle248 : PortOrder.Middle (edge g1681) 26 12 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1681) middle248grade 26 12 13 {3}
    [(2,3,false,0), (4,3,true,0), (1,2,false,0), (0,1,false,0), (6,0,true,0), (11,0,true,0), (7,6,false,0), (12,11,false,0), (8,7,true,0), (10,7,true,0), (13,12,true,0), (9,8,false,0), (14,13,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1681) (edge g13) middle248grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1688 : Universal (edge g1688) 16 :=
  LeafCertificates.relabel g1688 PortBatch.g589 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg589) (by decide)

theorem boundg1690 : Universal (edge g1690) 16 :=
  LeafCertificates.relabel g1690 PortBatch.g590 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg590) (by decide)

theorem middle249 : PortOrder.Middle (edge g1693) 26 12 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1693) middle249grade 26 12 13 {3}
    [(2,3,false,0), (4,3,true,0), (1,2,false,0), (0,1,false,0), (6,0,true,0), (10,0,true,0), (7,6,false,0), (11,10,false,0), (8,7,true,0), (12,11,true,0), (14,11,true,0), (9,8,true,0), (13,12,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1693) (edge g13) middle249grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1704 : Universal (edge g1704) 10 :=
  LeafCertificates.relabel g1704 g60 ([3, 2, 1, 0, 5, 4]).get false (by decide) (by decide) (by exact @boundg60) (by decide)

theorem boundg1714 : Universal (edge g1714) 20 :=
  LeafCertificates.relabel g1714 g66 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg66) (by decide)

theorem boundg1718 : Universal (edge g1718) 9 :=
  combine_pieces g1718 g5 g78 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    8 4 (by exact @boundg5) (by exact @boundg78) (by decide) (by decide)

theorem boundg1720 : Universal (edge g1720) 11 :=
  combine_pieces g1720 g5 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 6 (by exact @boundg5) (by exact @boundg101) (by decide) (by decide)

theorem boundg1741 : Universal (edge g1741) 5 :=
  PortSmall.certified g1741 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 2, 4]).get, ([2, 1, 4, 3, 0]).get, ([2, 4, 1, 0, 3]).get, ([1, 0, 4, 2, 3]).get, ([3, 0, 2, 1, 4]).get, ([0, 2, 3, 1, 4]).get, ([2, 1, 0, 3, 4]).get] (by decide) (by decide) (by decide)

theorem boundg1753 : Universal (edge g1753) 9 :=
  LeafCertificates.relabel g1753 g187 ([6, 5, 4, 3, 7, 0, 1, 2]).get true (by decide) (by decide) (by exact @boundg187) (by decide)

theorem middle250 : PortOrder.Middle (edge g1760) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1760) middle250grade 24 11 13 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,false,0), (12,11,true,0), (8,7,true,0), (9,8,false,0), (10,7,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1760) (edge g13) middle250grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1770 : Universal (edge g1770) 13 :=
  LeafCertificates.relabel g1770 PortBatch.g555 ([0, 1, 2, 3, 4, 6, 7, 8, 9, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg555) (by decide)

def g1778p0 : Rule (edge g1778) :=
  labelled_rule g1778 g193 g45 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg193) (by exact @boundg45) (by decide) (by decide)

theorem boundg1784 : Universal (edge g1784) 7 :=
  LeafCertificates.relabel g1784 g111 ([0, 1, 2, 3, 5, 4, 6]).get true (by decide) (by decide) (by exact @boundg111) (by decide)

def g1783p0 : Rule (edge g1783) :=
  labelled_rule g1783 g193 g23 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @boundg193) (by exact @boundg23) (by decide) (by decide)

def g1788p0 : Rule (edge g1788) :=
  labelled_rule g1788 g193 g21 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 10 (by exact @boundg193) (by exact @boundg21) (by decide) (by decide)

noncomputable def a55 : PortOrder.Rule (edge g1788) :=
  PortOrder.labelled g1788 (PortOrder.four 4 0 5 0) (PortOrder.four 4 0 8 0) (PortOrder.four 9 0 8 0)
    (PortOrder.forests g193 g3 g5 g3) (PortOrder.four_bounds g193 g3 g5 g3 (by exact @boundg193) (by exact @boundg3) (by exact @boundg5) (by exact @boundg3))
    a55roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1788.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g193 g3 g5 g3) p)) (a55roles e.1) (a55roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem middle251 : PortOrder.Middle (edge g1791) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1791) middle251grade 24 11 13 {4}
    [(3,4,true,0), (5,4,true,0), (2,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (9,0,false,0), (8,7,true,0), (10,9,true,0), (11,10,false,0), (12,11,true,0), (6,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1791) (edge g13) middle251grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1798 : Universal (edge g1798) 13 :=
  LeafCertificates.relabel g1798 PortBatch.g602 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg602) (by decide)

theorem boundg1820 : Universal (edge g1820) 10 :=
  LeafCertificates.relabel g1820 g20 ([0, 1, 2, 3, 4, 5, 8, 7, 6, 9]).get true (by decide) (by decide) (by exact @boundg20) (by decide)

theorem middle252 : PortOrder.Middle (edge g1836) 18 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1836) middle252grade 18 8 10 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (10,6,false,0), (8,7,true,0), (9,7,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1836) (edge g13) middle252grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle253 : PortOrder.Middle (edge g1846) 27 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1846) middle253grade 27 11 14 {3}
    [(2,3,false,0), (1,2,false,0), (0,1,true,0), (6,1,true,0), (11,0,false,0), (7,6,false,0), (10,6,false,0), (12,11,true,0), (8,7,true,0), (9,7,true,0), (13,12,false,0), (14,12,false,0), (4,3,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1846) (edge g13) middle253grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle254 : PortOrder.Middle (edge g1851) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1851) middle254grade 16 7 8 {2}
    [(1,2,false,0), (0,1,false,0), (5,0,true,0), (6,5,false,0), (9,5,false,0), (7,6,true,0), (8,6,true,0), (3,2,true,0), (4,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1851) (edge g13) middle254grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle255 : PortOrder.Middle (edge g1858) 18 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1858) middle255grade 18 8 10 {3}
    [(2,3,false,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1858) (edge g13) middle255grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1860p3 : Rule (edge g1860) :=
  labelled_rule g1860 g23 g26 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    4 3 (by exact @boundg23) (by exact @boundg26) (by decide) (by decide)

def g1860p2 : Rule (edge g1860) :=
  labelled_rule g1860 g45 g253 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    2 6 (by exact @boundg45) (by exact @boundg253) (by decide) (by decide)

def g1858p2 : Rule (edge g1858) :=
  labelled_rule g1858 g51 g253 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 6 (by exact @boundg51) (by exact @boundg253) (by decide) (by decide)

theorem middle256 : PortOrder.Middle (edge g1863) 22 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1863) middle256grade 22 8 11 {3}
    [(2,3,false,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (7,1,true,0), (9,0,false,0), (8,7,false,0), (10,9,true,0), (11,10,false,0), (12,10,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1863) (edge g13) middle256grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle257 : PortOrder.Middle (edge g1866) 26 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1866) middle257grade 26 10 13 {3}
    [(2,3,false,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (7,1,true,0), (11,0,false,0), (8,7,false,0), (10,7,false,0), (12,11,true,0), (9,8,true,0), (13,12,false,0), (14,12,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1866) (edge g13) middle257grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1870p1 : Rule (edge g1870) :=
  labelled_rule g1870 g2 g253 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @boundg2) (by exact @boundg253) (by decide) (by decide)

theorem middle258 : PortOrder.Middle (edge g1872) 27 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1872) middle258grade 27 11 15 {3}
    [(2,3,false,0), (1,2,false,0), (0,1,true,0), (7,1,true,0), (11,0,false,0), (8,7,false,0), (12,11,true,0), (9,8,true,0), (10,8,true,0), (13,12,false,0), (14,12,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1872) (edge g13) middle258grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1874p1 : Rule (edge g1874) :=
  labelled_rule g1874 g5 g253 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @boundg5) (by exact @boundg253) (by decide) (by decide)

theorem middle259 : PortOrder.Middle (edge g1879) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1879) middle259grade 20 9 11 {3}
    [(2,3,false,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (7,1,true,0), (8,7,false,0), (11,7,false,0), (9,8,true,0), (10,8,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1879) (edge g13) middle259grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle260 : PortOrder.Middle (edge g1884) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1884) middle260grade 22 10 11 {3}
    [(2,3,false,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (7,1,true,0), (12,0,false,0), (8,7,false,0), (11,7,false,0), (9,8,true,0), (10,8,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1884) (edge g13) middle260grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle261 : PortOrder.Middle (edge g1889) 26 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1889) middle261grade 26 10 13 {3}
    [(2,3,false,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (7,1,true,0), (12,0,false,0), (8,7,false,0), (13,12,true,0), (9,8,true,0), (10,8,true,0), (11,7,false,0), (14,13,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1889) (edge g13) middle261grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1896 : Universal (edge g1896) 17 :=
  LeafCertificates.relabel g1896 PortBatch.g616 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg616) (by decide)

theorem boundg1897 : Universal (edge g1897) 16 :=
  LeafCertificates.relabel g1897 PortBatch.g612 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg612) (by decide)

theorem boundg1908 : Universal (edge g1908) 12 :=
  LeafCertificates.relabel g1908 g117 ([1, 2, 3, 4, 5, 6, 0]).get false (by decide) (by decide) (by exact @boundg117) (by decide)

theorem boundg1909 : Universal (edge g1909) 13 :=
  LeafCertificates.relabel g1909 g116 ([1, 7, 8, 9, 10, 2, 3, 4, 5, 6, 0]).get false (by decide) (by decide) (by exact @boundg116) (by decide)

theorem middle262 : PortOrder.Middle (edge g1911) 26 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1911) middle262grade 26 11 14 {9}
    [(8,9,true,0), (10,9,true,0), (0,8,false,0), (1,0,true,0), (13,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (11,9,true,0), (12,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1911) (edge g13) middle262grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle263 : PortOrder.Middle (edge g1916) 28 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1916) middle263grade 28 13 15 {10}
    [(9,10,true,0), (11,10,true,0), (12,10,true,0), (0,9,false,0), (1,0,true,0), (14,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (8,7,false,0), (13,10,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1916) (edge g13) middle263grade {10} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle264 : PortOrder.Middle (edge g1920) 13 6 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1920) middle264grade 13 6 6 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,true,0), (6,0,false,0), (7,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1920) (edge g13) middle264grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1921 : Universal (edge g1921) 7 :=
  LeafCertificates.relabel g1921 g332 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg332) (by decide)

theorem boundg1922 : Universal (edge g1922) 7 :=
  LeafCertificates.relabel g1922 g291 ([0, 1, 3, 4, 5, 2, 6]).get true (by decide) (by decide) (by exact @boundg291) (by decide)

theorem boundg1930 : Universal (edge g1930) 9 :=
  LeafCertificates.relabel g1930 PortBatch.g614 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg614) (by decide)

theorem middle265 : PortOrder.Middle (edge g1932) 28 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1932) middle265grade 28 13 15 {0}
    [(1,0,true,0), (10,0,true,0), (2,1,false,0), (7,1,false,0), (11,10,false,0), (3,2,true,0), (8,7,false,0), (12,11,true,0), (13,11,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,true,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1932) (edge g13) middle265grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1934 : Universal (edge g1934) 10 :=
  LeafCertificates.relabel g1934 g68 ([1, 2, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @boundg68) (by decide)

theorem boundg1936 : Universal (edge g1936) 16 :=
  LeafCertificates.relabel g1936 PortBatch.g617 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg617) (by decide)

theorem middle266 : PortOrder.Middle (edge g1938) 28 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1938) middle266grade 28 13 16 {11}
    [(10,11,true,0), (12,11,true,0), (13,11,true,0), (0,10,false,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (8,7,false,0), (9,8,true,0), (14,11,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1938) (edge g13) middle266grade {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1940 : Universal (edge g1940) 17 :=
  LeafCertificates.relabel g1940 PortBatch.g624 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg624) (by decide)

theorem boundg1941 : Universal (edge g1941) 16 :=
  LeafCertificates.relabel g1941 PortBatch.g622 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg622) (by decide)

theorem boundg1942 : Universal (edge g1942) 18 :=
  LeafCertificates.relabel g1942 PortBatch.g625 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg625) (by decide)

theorem boundg1946 : Universal (edge g1946) 18 :=
  LeafCertificates.relabel g1946 PortBatch.g626 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg626) (by decide)

theorem boundg1948 : Universal (edge g1948) 8 :=
  LeafCertificates.relabel g1948 g158 ([0, 1, 2, 3, 5, 4, 6]).get true (by decide) (by decide) (by exact @boundg158) (by decide)

theorem middle267 : PortOrder.Middle (edge g1951) 26 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1951) middle267grade 26 11 14 {9}
    [(8,9,true,0), (10,9,true,0), (11,9,true,0), (0,8,false,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (12,9,true,0), (13,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1951) (edge g13) middle267grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1954 : Universal (edge g1954) 14 :=
  LeafCertificates.relabel g1954 PortBatch.g629 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg629) (by decide)

theorem middle268 : PortOrder.Middle (edge g1956) 27 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1956) middle268grade 27 11 14 {7}
    [(1,7,false,0), (0,1,true,0), (2,1,true,0), (9,0,false,0), (3,2,false,0), (10,9,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (11,10,false,0), (12,10,false,0), (13,10,false,0), (14,0,true,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1956) (edge g13) middle268grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle269 : PortOrder.Middle (edge g1959) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1959) middle269grade 15 6 7 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (0,4,false,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (9,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1959) (edge g13) middle269grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1960 : Universal (edge g1960) 8 :=
  LeafCertificates.relabel g1960 PortBatch.g300 ([7, 0, 6, 2, 1, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg300) (by decide)

theorem middle270 : PortOrder.Middle (edge g1969) 21 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1969) middle270grade 21 10 12 {3}
    [(2,3,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (11,0,false,0), (8,7,false,0), (9,8,true,0), (10,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1969) (edge g13) middle270grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1971 : Universal (edge g1971) 6 :=
  LeafCertificates.relabel g1971 g307 ([4, 2, 1, 3, 5, 0]).get false (by decide) (by decide) (by exact @boundg307) (by decide)

theorem boundg1974 : Universal (edge g1974) 6 :=
  LeafCertificates.relabel g1974 PortBatch.g482 ([0, 1, 2, 4, 3, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg482) (by decide)

theorem middle271 : PortOrder.Middle (edge g1975) 28 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1975) middle271grade 28 13 15 {3}
    [(2,3,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (10,0,true,0), (8,7,false,0), (11,10,false,0), (9,8,true,0), (12,11,true,0), (13,11,true,0), (14,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1975) (edge g13) middle271grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1981p0 : Rule (edge g1981) :=
  labelled_rule g1981 g13 g172 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg13) (by exact @boundg172) (by decide) (by decide)

theorem boundg1982 : Universal (edge g1982) 10 :=
  LeafCertificates.relabel g1982 PortBatch.g427 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg427) (by decide)

noncomputable def a70 : PortOrder.Rule (edge g1986) :=
  PortOrder.labelled g1986 (PortOrder.four 0 7 2 0) (PortOrder.four 0 8 2 0) (PortOrder.four 0 8 9 0)
    (PortOrder.forests g3 g120 g38 g3) (PortOrder.four_bounds g3 g120 g38 g3 (by exact @boundg3) (by exact @boundg120) (by exact @boundg38) (by exact @boundg3))
    a70roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1986.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g120 g38 g3) p)) (a70roles e.1) (a70roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1989 : Universal (edge g1989) 10 :=
  combine_pieces g1989 g11 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3]).get
    6 6 (by exact @boundg11) (by exact @boundg101) (by decide) (by decide)

theorem boundg1994 : Universal (edge g1994) 16 :=
  LeafCertificates.relabel g1994 PortBatch.g658 ([6, 5, 0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @PortBatch.boundg658) (by decide)

theorem middle272 : PortOrder.Middle (edge g1996) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1996) middle272grade 24 10 13 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (7,1,true,0), (8,0,false,0), (9,8,true,0), (10,8,true,0), (11,10,false,0), (12,10,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1996) (edge g13) middle272grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2000 : Universal (edge g2000) 14 :=
  LeafCertificates.relabel g2000 g76 ([0, 1, 2, 3, 7, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg76) (by decide)

theorem middle273 : PortOrder.Middle (edge g2001) 28 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2001) middle273grade 28 11 14 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,false,0), (0,1,true,0), (7,1,true,0), (8,0,false,0), (9,8,true,0), (12,8,true,0), (10,9,true,0), (13,12,false,0), (14,12,false,0), (11,10,false,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2001) (edge g13) middle273grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2003 : Universal (edge g2003) 14 :=
  LeafCertificates.relabel g2003 PortBatch.g634 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg634) (by decide)

noncomputable def a73 : PortOrder.Rule (edge g2005) :=
  PortOrder.labelled g2005 (PortOrder.four 0 6 0 2) (PortOrder.four 0 7 0 2) (PortOrder.four 0 7 0 8)
    (PortOrder.forests g3 g164 g3 g45) (PortOrder.four_bounds g3 g164 g3 g45 (by exact @boundg3) (by exact @boundg164) (by exact @boundg3) (by exact @boundg45))
    a73roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2005.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g164 g3 g45) p)) (a73roles e.1) (a73roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g2010p4 : Rule (edge g2010) :=
  labelled_rule g2010 g14 g92 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    4 4 (by exact @boundg14) (by exact @boundg92) (by decide) (by decide)

noncomputable def a75 : PortOrder.Rule (edge g2017) :=
  PortOrder.labelled g2017 (PortOrder.four 0 7 2 0) (PortOrder.four 0 8 2 0) (PortOrder.four 0 8 9 0)
    (PortOrder.forests g3 g158 g38 g3) (PortOrder.four_bounds g3 g158 g38 g3 (by exact @boundg3) (by exact @boundg158) (by exact @boundg38) (by exact @boundg3))
    a75roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2017.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g158 g38 g3) p)) (a75roles e.1) (a75roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2023 : Universal (edge g2023) 16 :=
  LeafCertificates.relabel g2023 PortBatch.g651 ([6, 5, 0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @PortBatch.boundg651) (by decide)

theorem middle274 : PortOrder.Middle (edge g2025) 22 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2025) middle274grade 22 9 12 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (7,1,true,0), (8,0,false,0), (9,8,true,0), (10,9,false,0), (11,9,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2025) (edge g13) middle274grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle275 : PortOrder.Middle (edge g2028) 28 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2028) middle275grade 28 10 14 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (7,1,true,0), (8,0,false,0), (9,8,true,0), (12,8,true,0), (10,9,false,0), (11,10,true,0), (5,3,true,0), (13,12,false,0), (14,12,false,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2028) (edge g13) middle275grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

noncomputable def a78 : PortOrder.Rule (edge g2031) :=
  PortOrder.labelled g2031 (PortOrder.four 0 6 2 0) (PortOrder.four 0 7 2 0) (PortOrder.four 0 7 8 0)
    (PortOrder.forests g3 g164 g38 g3) (PortOrder.four_bounds g3 g164 g38 g3 (by exact @boundg3) (by exact @boundg164) (by exact @boundg38) (by exact @boundg3))
    a78roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2031.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g164 g38 g3) p)) (a78roles e.1) (a78roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem middle276 : PortOrder.Middle (edge g2033) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2033) middle276grade 24 10 13 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (7,1,true,0), (8,0,false,0), (9,8,true,0), (10,9,false,0), (11,10,true,0), (12,10,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2033) (edge g13) middle276grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2041 : Universal (edge g2041) 16 :=
  LeafCertificates.relabel g2041 PortBatch.g653 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg653) (by decide)

theorem boundg2050 : Universal (edge g2050) 14 :=
  LeafCertificates.relabel g2050 g143 ([1, 0, 5, 6, 7, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg143) (by decide)

theorem boundg2061 : Universal (edge g2061) 12 :=
  LeafCertificates.relabel g2061 g171 ([3, 2, 0, 1, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg171) (by decide)

theorem boundg2068 : Universal (edge g2068) 16 :=
  LeafCertificates.relabel g2068 PortBatch.g660 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg660) (by decide)

theorem boundg2072 : Universal (edge g2072) 12 :=
  LeafCertificates.relabel g2072 g96 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg96) (by decide)

theorem boundg2086 : Universal (edge g2086) 16 :=
  LeafCertificates.relabel g2086 PortBatch.g665 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg665) (by decide)

theorem boundg2087 : Universal (edge g2087) 16 :=
  LeafCertificates.relabel g2087 PortBatch.g667 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg667) (by decide)

theorem boundg2098 : Universal (edge g2098) 14 :=
  LeafCertificates.relabel g2098 PortBatch.g668 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg668) (by decide)

theorem boundg2110 : Universal (edge g2110) 11 :=
  LeafCertificates.relabel g2110 g110 ([0, 5, 4, 6, 7, 8, 9, 10, 1, 2, 3]).get false (by decide) (by decide) (by exact @boundg110) (by decide)

theorem boundg2112 : Universal (edge g2112) 16 :=
  LeafCertificates.relabel g2112 PortBatch.g673 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg673) (by decide)

theorem boundg2117 : Universal (edge g2117) 14 :=
  LeafCertificates.relabel g2117 PortBatch.g674 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg674) (by decide)

theorem middle277 : PortOrder.Middle (edge g2124) 27 12 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2124) middle277grade 27 12 13 {9}
    [(0,9,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (6,1,false,0), (12,11,false,0), (13,11,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,6,true,0), (8,6,true,0), (14,11,false,0), (10,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2124) (edge g13) middle277grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2134 : Universal (edge g2134) 16 :=
  LeafCertificates.relabel g2134 g145 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg145) (by decide)

theorem boundg2136 : Universal (edge g2136) 18 :=
  LeafCertificates.relabel g2136 g148 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg148) (by decide)

theorem boundg2139 : Universal (edge g2139) 22 :=
  LeafCertificates.relabel g2139 g150 ([0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg150) (by decide)

theorem boundg2143 : Universal (edge g2143) 16 :=
  LeafCertificates.relabel g2143 PortBatch.g780 ([3, 2, 1, 0, 4, 5, 6, 7, 12, 11, 13, 14, 9, 8, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg780) (by decide)

theorem middle278 : PortOrder.Middle (edge g2145) 22 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2145) middle278grade 22 9 12 {4}
    [(3,4,true,0), (5,4,true,0), (2,3,false,0), (1,2,true,0), (0,1,false,0), (8,0,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (6,4,true,0), (7,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2145) (edge g13) middle278grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g2145p0 : Rule (edge g2145) :=
  labelled_rule g2145 g3 g156 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg156) (by decide) (by decide)

theorem middle279 : PortOrder.Middle (edge g2149) 24 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2149) middle279grade 24 10 14 {4}
    [(3,4,true,0), (5,4,true,0), (2,3,false,0), (1,2,true,0), (0,1,false,0), (8,0,true,0), (9,8,false,0), (10,8,false,0), (11,10,true,0), (12,10,true,0), (6,4,true,0), (7,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2149) (edge g13) middle279grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle280 : PortOrder.Middle (edge g2154) 28 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2154) middle280grade 28 13 16 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (2,3,false,0), (1,2,true,0), (0,1,false,0), (8,0,true,0), (9,8,false,0), (12,8,false,0), (10,9,true,0), (11,10,false,0), (13,12,true,0), (14,12,true,0), (7,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2154) (edge g13) middle280grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2157 : Universal (edge g2157) 7 :=
  LeafCertificates.relabel g2157 g164 ([4, 3, 5, 1, 0, 2]).get false (by decide) (by decide) (by exact @boundg164) (by decide)

theorem boundg2159 : Universal (edge g2159) 16 :=
  LeafCertificates.relabel g2159 g166 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg166) (by decide)

theorem middle281 : PortOrder.Middle (edge g2161) 24 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2161) middle281grade 24 10 14 {4}
    [(3,4,true,0), (2,3,false,0), (1,2,true,0), (0,1,false,0), (8,0,true,0), (9,8,false,0), (10,9,true,0), (11,10,false,0), (12,10,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2161) (edge g13) middle281grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2169 : Universal (edge g2169) 16 :=
  LeafCertificates.relabel g2169 g98 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg98) (by decide)

theorem boundg2171 : Universal (edge g2171) 18 :=
  LeafCertificates.relabel g2171 g104 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg104) (by decide)

theorem boundg2174 : Universal (edge g2174) 22 :=
  LeafCertificates.relabel g2174 g108 ([0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg108) (by decide)

theorem middle282 : PortOrder.Middle (edge g2179) 28 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2179) middle282grade 28 13 16 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (2,3,false,0), (1,2,true,0), (0,1,false,0), (8,0,true,0), (9,8,false,0), (12,8,false,0), (10,9,false,0), (13,12,true,0), (14,12,true,0), (11,10,true,0), (7,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2179) (edge g13) middle282grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2183 : Universal (edge g2183) 15 :=
  LeafCertificates.relabel g2183 g128 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg128) (by decide)

theorem boundg2200 : Universal (edge g2200) 28 :=
  LeafCertificates.relabel g2200 g25 ([0, 1, 2, 7, 8, 9, 3, 4, 5, 6, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg25) (by decide)

theorem boundg2211 : Universal (edge g2211) 12 :=
  combine_pieces g2211 g51 g253 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 6 (by exact @boundg51) (by exact @boundg253) (by decide) (by decide)

theorem boundg2213 : Universal (edge g2213) 12 :=
  combine_pieces g2213 g55 g253 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 6 (by exact @boundg55) (by exact @boundg253) (by decide) (by decide)

theorem boundg2219 : Universal (edge g2219) 10 :=
  LeafCertificates.relabel g2219 g91 ([5, 2, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @boundg91) (by decide)

theorem boundg2221 : Universal (edge g2221) 12 :=
  LeafCertificates.relabel g2221 PortBatch.g687 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg687) (by decide)

theorem boundg2228 : Universal (edge g2228) 13 :=
  LeafCertificates.relabel g2228 PortBatch.g686 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg686) (by decide)

theorem boundg2241 : Universal (edge g2241) 8 :=
  combine_pieces g2241 g5 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4]).get
    8 3 (by exact @boundg5) (by exact @boundg26) (by decide) (by decide)

theorem middle283 : PortOrder.Middle (edge g2247) 28 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2247) middle283grade 28 13 16 {11}
    [(10,11,true,0), (12,11,true,0), (13,11,true,0), (9,10,false,0), (0,9,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (6,2,false,0), (4,3,true,0), (5,3,true,0), (7,6,true,0), (8,6,true,0), (14,11,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2247) (edge g13) middle283grade {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle284 : PortOrder.Middle (edge g2254) 24 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2254) middle284grade 24 10 14 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2254) (edge g13) middle284grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2255 : Universal (edge g2255) 14 :=
  LeafCertificates.relabel g2255 PortBatch.g681 ([1, 0, 9, 8, 10, 11, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg681) (by decide)

theorem boundg2261 : Universal (edge g2261) 9 :=
  LeafCertificates.relabel g2261 g106 ([1, 0, 3, 2, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg106) (by decide)

theorem boundg2267 : Universal (edge g2267) 12 :=
  combine_pieces g2267 g171 g52 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 4 (by exact @boundg171) (by exact @boundg52) (by decide) (by decide)

theorem boundg2272 : Universal (edge g2272) 16 :=
  LeafCertificates.relabel g2272 g118 ([1, 0, 9, 8, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg118) (by decide)

theorem boundg2274 : Universal (edge g2274) 22 :=
  LeafCertificates.relabel g2274 g160 ([1, 0, 8, 9, 10, 11, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg160) (by decide)

theorem middle285 : PortOrder.Middle (edge g2275) 28 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2275) middle285grade 28 12 14 {10}
    [(9,10,true,0), (11,10,true,0), (12,10,true,0), (0,9,false,0), (14,9,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (6,2,true,0), (4,3,false,0), (5,3,false,0), (7,6,false,0), (8,6,false,0), (13,10,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2275) (edge g13) middle285grade {10} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2276 : Universal (edge g2276) 15 :=
  LeafCertificates.relabel g2276 g132 ([1, 0, 9, 8, 10, 11, 12, 13, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg132) (by decide)

theorem middle286 : PortOrder.Middle (edge g2280) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2280) middle286grade 24 11 13 {8}
    [(7,8,true,0), (9,8,true,0), (0,7,false,0), (12,7,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2280) (edge g13) middle286grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2283 : Universal (edge g2283) 14 :=
  LeafCertificates.relabel g2283 PortBatch.g20 ([1, 0, 9, 8, 10, 11, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg20) (by decide)

theorem boundg2285 : Universal (edge g2285) 14 :=
  LeafCertificates.relabel g2285 g140 ([1, 0, 9, 8, 10, 11, 12, 13, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg140) (by decide)

theorem middle287 : PortOrder.Middle (edge g2297) 28 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2297) middle287grade 28 10 14 {10}
    [(9,10,true,0), (11,10,true,0), (12,10,true,0), (0,9,false,0), (1,0,true,0), (14,0,true,0), (2,1,false,0), (3,2,true,0), (6,2,true,0), (4,3,false,0), (5,3,false,0), (7,6,false,0), (8,6,false,0), (13,10,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2297) (edge g13) middle287grade {10} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle288 : PortOrder.Middle (edge g2302) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2302) middle288grade 24 10 13 {8}
    [(7,8,true,0), (9,8,true,0), (0,7,false,0), (1,0,true,0), (12,0,true,0), (2,1,false,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2302) (edge g13) middle288grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2304 : Universal (edge g2304) 14 :=
  LeafCertificates.relabel g2304 PortBatch.g677 ([1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 0]).get true (by decide) (by decide) (by exact @PortBatch.boundg677) (by decide)

theorem boundg2314 : Universal (edge g2314) 16 :=
  LeafCertificates.relabel g2314 PortBatch.g705 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg705) (by decide)

theorem boundg2315 : Universal (edge g2315) 18 :=
  LeafCertificates.relabel g2315 PortBatch.g712 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg712) (by decide)

theorem middle289 : PortOrder.Middle (edge g2317) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2317) middle289grade 19 8 9 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,1,false,0), (4,3,false,0), (5,3,false,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2317) (edge g13) middle289grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2319 : Universal (edge g2319) 5 :=
  LeafCertificates.relabel g2319 PortBatch.g358 ([1, 2, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

theorem boundg2321 : Universal (edge g2321) 18 :=
  LeafCertificates.relabel g2321 PortBatch.g713 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg713) (by decide)

theorem middle290 : PortOrder.Middle (edge g2323) 26 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2323) middle290grade 26 10 14 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (9,0,false,0), (3,2,false,0), (10,9,true,0), (4,3,true,0), (5,3,true,0), (11,10,false,0), (12,10,false,0), (13,10,false,0), (14,0,true,0), (7,6,true,0), (8,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2323) (edge g13) middle290grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle291 : PortOrder.Middle (edge g2327) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2327) middle291grade 13 5 6 {5}
    [(0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (6,5,true,0), (7,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2327) (edge g13) middle291grade {5} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle292 : PortOrder.Middle (edge g2333) 18 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2333) middle292grade 18 7 9 {7}
    [(1,7,false,0), (0,1,true,0), (2,1,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (10,0,true,0), (8,7,true,0), (9,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2333) (edge g13) middle292grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle293 : PortOrder.Middle (edge g2338) 20 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2338) middle293grade 20 7 10 {7}
    [(1,7,false,0), (0,1,true,0), (2,1,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (11,0,true,0), (8,7,true,0), (10,0,false,0), (9,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2338) (edge g13) middle293grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle294 : PortOrder.Middle (edge g2343) 26 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2343) middle294grade 26 11 14 {7}
    [(1,7,false,0), (0,1,true,0), (2,1,true,0), (10,0,false,0), (3,2,false,0), (11,10,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (12,11,false,0), (13,11,false,0), (8,7,true,0), (14,0,true,0), (9,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2343) (edge g13) middle294grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2347 : Universal (edge g2347) 15 :=
  LeafCertificates.relabel g2347 PortBatch.g707 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg707) (by decide)

theorem middle295 : PortOrder.Middle (edge g2349) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2349) middle295grade 16 6 8 {0}
    [(1,0,true,0), (5,0,true,0), (2,1,false,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (3,2,false,0), (4,2,false,0), (9,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2349) (edge g13) middle295grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle296 : PortOrder.Middle (edge g2352) 27 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2352) middle296grade 27 11 14 {7}
    [(1,7,false,0), (0,1,true,0), (2,1,true,0), (10,0,false,0), (3,2,false,0), (11,10,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (8,7,true,0), (9,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2352) (edge g13) middle296grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle297 : PortOrder.Middle (edge g2356) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2356) middle297grade 16 7 8 {2}
    [(1,2,false,0), (0,1,true,0), (5,0,false,0), (6,5,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (3,2,true,0), (4,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2356) (edge g13) middle297grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g2360p2 : Rule (edge g2360) :=
  labelled_rule g2360 g24 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2)]).get
    2 4 (by exact @boundg24) (by exact @boundg52) (by decide) (by decide)

theorem boundg2364 : Universal (edge g2364) 10 :=
  combine_pieces g2364 g60 g69 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @boundg60) (by exact @boundg69) (by decide) (by decide)

theorem boundg2384 : Universal (edge g2384) 16 :=
  LeafCertificates.relabel g2384 PortBatch.g722 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg722) (by decide)

theorem boundg2417 : Universal (edge g2417) 16 :=
  LeafCertificates.relabel g2417 PortBatch.g737 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg737) (by decide)

theorem boundg2435 : Universal (edge g2435) 16 :=
  LeafCertificates.relabel g2435 PortBatch.g741 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg741) (by decide)

theorem boundg2467 : Universal (edge g2467) 8 :=
  LeafCertificates.relabel g2467 g129 ([2, 0, 1, 6, 7, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg129) (by decide)

theorem middle298 : PortOrder.Middle (edge g2471) 27 12 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2471) middle298grade 27 12 13 {9}
    [(0,9,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (6,1,false,0), (12,11,false,0), (13,11,false,0), (3,2,false,0), (7,6,true,0), (8,6,true,0), (4,3,true,0), (5,3,true,0), (14,11,false,0), (10,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2471) (edge g13) middle298grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2479 : Universal (edge g2479) 16 :=
  LeafCertificates.relabel g2479 PortBatch.g749 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg749) (by decide)

theorem boundg2497 : Universal (edge g2497) 16 :=
  LeafCertificates.relabel g2497 PortBatch.g752 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg752) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
