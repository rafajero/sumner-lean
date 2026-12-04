import Sumner_LeafCertificates
import Sumner_PureSites03
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x05
import Sumner_PureSitesLayer01x06
import Sumner_PureSitesLayer01x07
import Sumner_PureSitesLayer01x08
import Sumner_PureSitesLayer01x09
import Sumner_PureSitesLayer01x10
import Sumner_PureSitesLayer01x11
import Sumner_PureSitesLayer01x12
import Sumner_PureSitesLayer01x13
import Sumner_PureSitesLayer01x14
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer03x03
import Sumner_PureSitesLayer03x04
import Sumner_PureSitesLayer04x02
import Sumner_PureSitesLayer04x03
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer05x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg1510 : Universal (edge g1510) 4 :=
  LeafCertificates.relabel g1510 g1386 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg1386) (by decide)

theorem boundg1520 : Universal (edge g1520) 11 :=
  combine_pieces g1520 g1472 g1103 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 4 (by exact @boundg1472) (by exact @boundg1103) (by decide) (by decide)

theorem boundg1521 : Universal (edge g1521) 12 :=
  combine_pieces g1521 g1501 g1475 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    7 7 (by exact @boundg1501) (by exact @boundg1475) (by decide) (by decide)

theorem boundg1525 : Universal (edge g1525) 12 :=
  combine_pieces g1525 g1501 g1483 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    7 7 (by exact @boundg1501) (by exact @boundg1483) (by decide) (by decide)

noncomputable def site125393898v9 : LeafCertificates.Entry :=
  ⟨"c16-125393898",PortBatch.entry125393898.tree,9,false,12,LeafCertificates.tail PortBatch.entry125393898.tree 9 false g1502 28 12
    (by exact @PortBatch.case125393898) (by exact @boundg1502) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1539 : Universal (edge g1539) 28 :=
  LeafCertificates.relabel g1539 g1502 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1502) (by decide)

theorem boundg1545 : Universal (edge g1545) 9 :=
  LeafCertificates.relabel g1545 g1349 ([0, 1, 2, 3, 6, 5, 4, 8, 7]).get false (by decide) (by decide) (by exact @boundg1349) (by decide)

def g1547p6 : Rule (edge g1547) :=
  labelled_rule g1547 g3 g1548 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg1548) (by decide) (by decide)

theorem boundg1552 : Universal (edge g1552) 10 :=
  LeafCertificates.relabel g1552 g1337 ([0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @boundg1337) (by decide)

def g1556p0 : Rule (edge g1556) :=
  labelled_rule g1556 g1557 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @boundg1557) (by exact @boundg3) (by decide) (by decide)

noncomputable def a28 : PortOrder.Rule (edge g1558) :=
  PortOrder.labelled g1558 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 13 11 0)
    (PortOrder.forests g3 g14 g1363 g3) (PortOrder.four_bounds g3 g14 g1363 g3 (by exact @boundg3) (by exact @boundg14) (by exact @boundg1363) (by exact @boundg3))
    a28roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1558.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g14 g1363 g3) p)) (a28roles e.1) (a28roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1571 : Universal (edge g1571) 9 :=
  combine_pieces g1571 g1501 g1350 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg1501) (by exact @boundg1350) (by decide) (by decide)

theorem boundg1573 : Universal (edge g1573) 16 :=
  by_window ([g1573p5, g1573p1] : List (Rule (edge g1573))).get 16 0 8 (by decide) (by decide)

def g1576p6 : Rule (edge g1576) :=
  labelled_rule g1576 g3 g1577 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg1577) (by decide) (by decide)

def g1579p0 : Rule (edge g1579) :=
  labelled_rule g1579 g1581 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg1581) (by exact @boundg3) (by decide) (by decide)

noncomputable def a29 : PortOrder.Rule (edge g1586) :=
  PortOrder.labelled g1586 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 13 11 0)
    (PortOrder.forests g3 g1103 g1363 g3) (PortOrder.four_bounds g3 g1103 g1363 g3 (by exact @boundg3) (by exact @boundg1103) (by exact @boundg1363) (by exact @boundg3))
    a29roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1586.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1103 g1363 g3) p)) (a29roles e.1) (a29roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site125394034v0 : LeafCertificates.Entry :=
  ⟨"c16-125394034",PortBatch.entry125394034.tree,0,true,0,LeafCertificates.tail PortBatch.entry125394034.tree 0 true g1599 17 0
    (by exact @PortBatch.case125394034) (by exact @boundg1599) (by decide) {0,1,6,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1618 : Universal (edge g1618) 9 :=
  LeafCertificates.relabel g1618 g1406 ([0, 1, 2, 3, 6, 5, 4, 8, 7]).get false (by decide) (by decide) (by exact @boundg1406) (by decide)

theorem boundg1628 : Universal (edge g1628) 11 :=
  LeafCertificates.relabel g1628 g1382 ([1, 2, 3, 4, 5, 0, 8, 7, 6, 10, 9]).get false (by decide) (by decide) (by exact @boundg1382) (by decide)

theorem boundg1633 : Universal (edge g1633) 13 :=
  combine_pieces g1633 g1634 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3]).get
    13 4 (by exact @boundg1634) (by exact @boundg14) (by decide) (by decide)

theorem boundg1636 : Universal (edge g1636) 14 :=
  combine_pieces g1636 g2 g1637 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 9 (by exact @boundg2) (by exact @boundg1637) (by decide) (by decide)

theorem boundg1640 : Universal (edge g1640) 15 :=
  combine_pieces g1640 g2 g1434 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 10 (by exact @boundg2) (by exact @boundg1434) (by decide) (by decide)

theorem boundg1641 : Universal (edge g1641) 16 :=
  combine_pieces g1641 g1436 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3]).get
    16 4 (by exact @boundg1436) (by exact @boundg14) (by decide) (by decide)

theorem boundg1654 : Universal (edge g1654) 9 :=
  combine_pieces g1654 g1501 g1407 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg1501) (by exact @boundg1407) (by decide) (by decide)

theorem boundg1659 : Universal (edge g1659) 11 :=
  combine_pieces g1659 g1501 g1660 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 6 (by exact @boundg1501) (by exact @boundg1660) (by decide) (by decide)

theorem boundg1665 : Universal (edge g1665) 13 :=
  combine_pieces g1665 g1634 g1103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3]).get
    13 4 (by exact @boundg1634) (by exact @boundg1103) (by decide) (by decide)

theorem boundg1666 : Universal (edge g1666) 14 :=
  combine_pieces g1666 g1501 g1637 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 9 (by exact @boundg1501) (by exact @boundg1637) (by decide) (by decide)

noncomputable def site125394297v9 : LeafCertificates.Entry :=
  ⟨"c16-125394297",PortBatch.entry125394297.tree,9,true,11,LeafCertificates.tail PortBatch.entry125394297.tree 9 true g1667 27 11
    (by exact @PortBatch.case125394297) (by exact @boundg1667) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394306v9 : LeafCertificates.Entry :=
  ⟨"c16-125394306",PortBatch.entry125394306.tree,9,false,11,LeafCertificates.tail PortBatch.entry125394306.tree 9 false g1667 27 11
    (by exact @PortBatch.case125394306) (by exact @boundg1667) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1698 : Universal (edge g1698) 27 :=
  LeafCertificates.relabel g1698 g1667 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1667) (by decide)

theorem boundg1701 : Universal (edge g1701) 20 :=
  combine_pieces g1701 g1702 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 6 (by exact @boundg1702) (by exact @boundg11) (by decide) (by decide)

theorem boundg1705 : Universal (edge g1705) 22 :=
  combine_pieces g1705 g1706 g52 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 4 (by exact @boundg1706) (by exact @boundg52) (by decide) (by decide)

noncomputable def a35 : PortOrder.Rule (edge g1709) :=
  PortOrder.labelled g1709 (PortOrder.four 0 4 7 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 11 8 0)
    (PortOrder.forests g3 g14 g1710 g3) (PortOrder.four_bounds g3 g14 g1710 g3 (by exact @boundg3) (by exact @boundg14) (by exact @boundg1710) (by exact @boundg3))
    a35roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1709.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g14 g1710 g3) p)) (a35roles e.1) (a35roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g1711p0 : Rule (edge g1711) :=
  labelled_rule g1711 g1712 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1712) (by exact @boundg3) (by decide) (by decide)

theorem boundg1715 : Universal (edge g1715) 22 :=
  combine_pieces g1715 g1302 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg1302) (by exact @boundg44) (by decide) (by decide)

theorem boundg1716 : Universal (edge g1716) 26 :=
  combine_pieces g1716 g1717 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    26 1 (by exact @boundg1717) (by exact @boundg13) (by decide) (by decide)

noncomputable def site125432633v9 : LeafCertificates.Entry :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,9,true,12,LeafCertificates.tail PortBatch.entry125432633.tree 9 true g1719 28 12
    (by exact @PortBatch.case125432633) (by exact @boundg1719) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1721p0 : Rule (edge g1721) :=
  labelled_rule g1721 g1722 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1722) (by exact @boundg3) (by decide) (by decide)

theorem boundg1726 : Universal (edge g1726) 8 :=
  LeafCertificates.relabel g1726 g1710 ([6, 2, 3, 4, 5, 1, 0]).get true (by decide) (by decide) (by exact @boundg1710) (by decide)

theorem boundg1728 : Universal (edge g1728) 14 :=
  LeafCertificates.relabel g1728 g1722 ([0, 1, 2, 3, 4, 11, 10, 9, 13, 12, 7, 6, 5, 8]).get false (by decide) (by decide) (by exact @boundg1722) (by decide)

noncomputable def site125432669v0 : LeafCertificates.Entry :=
  ⟨"c16-125432669",PortBatch.entry125432669.tree,0,true,0,LeafCertificates.tail PortBatch.entry125432669.tree 0 true g1730 18 0
    (by exact @PortBatch.case125432669) (by exact @boundg1730) (by decide) {0,1,6,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1732 : Universal (edge g1732) 19 :=
  PortOrder.by_crossing ([g1732p6] : List (Rule (edge g1732))).get ([a40] : List (PortOrder.Rule (edge g1732))).get 19 9 (by decide) (by decide) (by decide)

theorem boundg1738 : Universal (edge g1738) 11 :=
  combine_pieces g1738 g1739 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @boundg1739) (by exact @boundg1288) (by decide) (by decide)

theorem boundg1744 : Universal (edge g1744) 12 :=
  combine_pieces g1744 g1745 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 4 (by exact @boundg1745) (by exact @boundg1288) (by decide) (by decide)

noncomputable def a42 : PortOrder.Rule (edge g1743) :=
  PortOrder.labelled g1743 (PortOrder.four 4 0 7 0) (PortOrder.four 4 0 8 0) (PortOrder.four 11 0 8 0)
    (PortOrder.forests g1735 g3 g1710 g3) (PortOrder.four_bounds g1735 g3 g1710 g3 (by exact @boundg1735) (by exact @boundg3) (by exact @boundg1710) (by exact @boundg3))
    a42roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1743.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1735 g3 g1710 g3) p)) (a42roles e.1) (a42roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1747 : Universal (edge g1747) 27 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1747))).get ([a43, a44] : List (PortOrder.Rule (edge g1747))).get 27 13 (by decide) (by decide) (by decide)

theorem boundg1751 : Universal (edge g1751) 26 :=
  combine_pieces g1751 g1752 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    26 1 (by exact @boundg1752) (by exact @boundg13) (by decide) (by decide)

noncomputable def site125432669v9 : LeafCertificates.Entry :=
  ⟨"c16-125432669",PortBatch.entry125432669.tree,9,false,12,LeafCertificates.tail PortBatch.entry125432669.tree 9 false g1754 28 12
    (by exact @PortBatch.case125432669) (by exact @boundg1754) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125432669v10 : LeafCertificates.Entry :=
  ⟨"c16-125432669",PortBatch.entry125432669.tree,10,true,12,LeafCertificates.tail PortBatch.entry125432669.tree 10 true g1307 28 12
    (by exact @PortBatch.case125432669) (by exact @boundg1307) (by decide) {10,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1758 : Universal (edge g1758) 11 :=
  combine_pieces g1758 g1745 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg1745) (by exact @boundg24) (by decide) (by decide)

theorem boundg1764 : Universal (edge g1764) 11 :=
  LeafCertificates.relabel g1764 g1745 ([0, 3, 4, 5, 6, 7, 1, 2]).get false (by decide) (by decide) (by exact @boundg1745) (by decide)

theorem boundg1766 : Universal (edge g1766) 14 :=
  LeafCertificates.relabel g1766 g1712 ([7, 6, 5, 4, 8, 11, 10, 9, 13, 12, 1, 2, 3, 0]).get true (by decide) (by decide) (by exact @boundg1712) (by decide)

noncomputable def site125432669v15 : LeafCertificates.Entry :=
  ⟨"c16-125432669",PortBatch.entry125432669.tree,15,true,12,LeafCertificates.tail PortBatch.entry125432669.tree 15 true g1767 28 12
    (by exact @PortBatch.case125432669) (by exact @boundg1767) (by decide) {15,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1777 : Universal (edge g1777) 11 :=
  combine_pieces g1777 g1778 g1288 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 4 (by exact @boundg1778) (by exact @boundg1288) (by decide) (by decide)

def g1781p4 : Rule (edge g1781) :=
  labelled_rule g1781 g3 g1782 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg1782) (by decide) (by decide)

noncomputable def a52 : PortOrder.Rule (edge g1781) :=
  PortOrder.labelled g1781 (PortOrder.four 4 0 7 0) (PortOrder.four 4 0 8 0) (PortOrder.four 11 0 8 0)
    (PortOrder.forests g193 g3 g1710 g3) (PortOrder.four_bounds g193 g3 g1710 g3 (by exact @boundg193) (by exact @boundg3) (by exact @boundg1710) (by exact @boundg3))
    a52roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1781.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g193 g3 g1710 g3) p)) (a52roles e.1) (a52roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1785 : Universal (edge g1785) 27 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1785))).get ([a53, a54] : List (PortOrder.Rule (edge g1785))).get 27 13 (by decide) (by decide) (by decide)

def g1788p4 : Rule (edge g1788) :=
  labelled_rule g1788 g3 g1789 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg3) (by exact @boundg1789) (by decide) (by decide)

def g1791p2 : Rule (edge g1791) :=
  labelled_rule g1791 g3 g1793 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg3) (by exact @boundg1793) (by decide) (by decide)

theorem boundg1795 : Universal (edge g1795) 14 :=
  combine_pieces g1795 g1402 g1796 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 9 (by exact @boundg1402) (by exact @boundg1796) (by decide) (by decide)

theorem boundg1800 : Universal (edge g1800) 22 :=
  LeafCertificates.relabel g1800 g1302 ([6, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg1302) (by decide)

theorem boundg1802 : Universal (edge g1802) 24 :=
  LeafCertificates.relabel g1802 g1305 ([6, 0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 7]).get false (by decide) (by decide) (by exact @boundg1305) (by decide)

theorem boundg1804 : Universal (edge g1804) 28 :=
  LeafCertificates.relabel g1804 g1307 ([6, 0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1307) (by decide)

theorem boundg1808 : Universal (edge g1808) 20 :=
  by_window ([g1808p0] : List (Rule (edge g1808))).get 20 10 0 (by decide) (by decide)

theorem boundg1811 : Universal (edge g1811) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1811))).get ([a58] : List (PortOrder.Rule (edge g1811))).get 22 11 (by decide) (by decide) (by decide)

noncomputable def site206683162v7 : LeafCertificates.Entry :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,7,true,2,LeafCertificates.tail PortBatch.entry206683162.tree 7 true g1818 20 2
    (by exact @PortBatch.case206683162) (by exact @boundg1818) (by decide) {7,1,8,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1826 : Universal (edge g1826) 9 :=
  LeafCertificates.relabel g1826 g1796 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg1796) (by decide)

noncomputable def site206683162v11 : LeafCertificates.Entry :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,11,false,12,LeafCertificates.tail PortBatch.entry206683162.tree 11 false g1827 28 12
    (by exact @PortBatch.case206683162) (by exact @boundg1827) (by decide) {11,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1841 : Universal (edge g1841) 7 :=
  LeafCertificates.relabel g1841 g1002 ([2, 3, 4, 5, 6, 1, 0]).get true (by decide) (by decide) (by exact @boundg1002) (by decide)

theorem boundg1849 : Universal (edge g1849) 5 :=
  LeafCertificates.relabel g1849 g1176 ([2, 0, 1, 3]).get true (by decide) (by decide) (by exact @boundg1176) (by decide)

theorem boundg1852 : Universal (edge g1852) 9 :=
  combine_pieces g1852 g1853 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    6 4 (by exact @boundg1853) (by exact @boundg69) (by decide) (by decide)

def g1855p5 : Rule (edge g1855) :=
  labelled_rule g1855 g1856 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5]).get
    6 0 (by exact @boundg1856) (by exact @boundg3) (by decide) (by decide)

theorem boundg1870 : Universal (edge g1870) 16 :=
  by_window ([g1870p6, g1870p1] : List (Rule (edge g1870))).get 16 8 0 (by decide) (by decide)

theorem boundg1874 : Universal (edge g1874) 16 :=
  by_window ([g1874p6, g1874p1] : List (Rule (edge g1874))).get 16 8 0 (by decide) (by decide)

def g1879p1 : Rule (edge g1879) :=
  labelled_rule g1879 g3 g1881 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg3) (by exact @boundg1881) (by decide) (by decide)

theorem boundg1893 : Universal (edge g1893) 16 :=
  by_window ([g1893p0, g1893p2] : List (Rule (edge g1893))).get 16 8 0 (by decide) (by decide)

def g1899p0 : Rule (edge g1899) :=
  labelled_rule g1899 g3 g1900 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg1900) (by decide) (by decide)

def g1903p0 : Rule (edge g1903) :=
  labelled_rule g1903 g3 g1904 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg1904) (by decide) (by decide)

noncomputable def site215010824v4 : LeafCertificates.Entry :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,4,false,12,LeafCertificates.tail PortBatch.entry215010824.tree 4 false g1906 28 12
    (by exact @PortBatch.case215010824) (by exact @boundg1906) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215010824v5 : LeafCertificates.Entry :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,5,false,12,LeafCertificates.tail PortBatch.entry215010824.tree 5 false g1906 28 12
    (by exact @PortBatch.case215010824) (by exact @boundg1906) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215010824v6 : LeafCertificates.Entry :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,6,false,12,LeafCertificates.tail PortBatch.entry215010824.tree 6 false g1906 28 12
    (by exact @PortBatch.case215010824) (by exact @boundg1906) (by decide) {6,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1911p1 : Rule (edge g1911) :=
  labelled_rule g1911 g1915 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg1915) (by exact @boundg3) (by decide) (by decide)

def g1916p0 : Rule (edge g1916) :=
  labelled_rule g1916 g3 g1919 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1919) (by decide) (by decide)

theorem boundg1927 : Universal (edge g1927) 5 :=
  LeafCertificates.relabel g1927 g1107 ([0, 2, 1, 3, 4]).get true (by decide) (by decide) (by exact @boundg1107) (by decide)

theorem boundg1928 : Universal (edge g1928) 21 :=
  combine_pieces g1928 g1929 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inl 11]).get
    21 3 (by exact @boundg1929) (by exact @boundg26) (by decide) (by decide)

theorem boundg1932 : Universal (edge g1932) 28 :=
  ScoreSeed.by_scores ([g1932p1, g1932p0] : List (Rule (edge g1932))).get 28 13 15 (by decide) middle265

noncomputable def site215010824v15 : LeafCertificates.Entry :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,15,true,12,LeafCertificates.tail PortBatch.entry215010824.tree 15 true g1938 28 12
    (by exact @PortBatch.case215010824) (by exact @boundg1938) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1943 : Universal (edge g1943) 20 :=
  combine_pieces g1943 g1944 g26 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 3 (by exact @boundg1944) (by exact @boundg26) (by decide) (by decide)

noncomputable def site215011848v4 : LeafCertificates.Entry :=
  ⟨"c16-215011848",PortBatch.entry215011848.tree,4,false,12,LeafCertificates.tail PortBatch.entry215011848.tree 4 false g1947 28 12
    (by exact @PortBatch.case215011848) (by exact @boundg1947) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215011848v5 : LeafCertificates.Entry :=
  ⟨"c16-215011848",PortBatch.entry215011848.tree,5,false,12,LeafCertificates.tail PortBatch.entry215011848.tree 5 false g1947 28 12
    (by exact @PortBatch.case215011848) (by exact @boundg1947) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215011848v6 : LeafCertificates.Entry :=
  ⟨"c16-215011848",PortBatch.entry215011848.tree,6,false,12,LeafCertificates.tail PortBatch.entry215011848.tree 6 false g1947 28 12
    (by exact @PortBatch.case215011848) (by exact @boundg1947) (by decide) {6,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1950 : Universal (edge g1950) 26 :=
  combine_pieces g1950 g1951 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    26 1 (by exact @boundg1951) (by exact @boundg13) (by decide) (by decide)

theorem boundg1958 : Universal (edge g1958) 16 :=
  combine_pieces g1958 g1959 g593 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 6 (by exact @boundg1959) (by exact @boundg593) (by decide) (by decide)

def g1965p3 : Rule (edge g1965) :=
  labelled_rule g1965 g3 g1966 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg1966) (by decide) (by decide)

theorem boundg1973 : Universal (edge g1973) 10 :=
  by_window ([g1973p0, g1973p3] : List (Rule (edge g1973))).get 10 0 5 (by decide) (by decide)

def g1975p1 : Rule (edge g1975) :=
  labelled_rule g1975 g1976 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg1976) (by exact @boundg3) (by decide) (by decide)

def g1978p0 : Rule (edge g1978) :=
  labelled_rule g1978 g13 g1979 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg13) (by exact @boundg1979) (by decide) (by decide)

def g1978p3 : Rule (edge g1978) :=
  labelled_rule g1978 g3 g1980 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg1980) (by decide) (by decide)

noncomputable def site215011848v15 : LeafCertificates.Entry :=
  ⟨"c16-215011848",PortBatch.entry215011848.tree,15,false,12,LeafCertificates.tail PortBatch.entry215011848.tree 15 false g1938 28 12
    (by exact @PortBatch.case215011848) (by exact @boundg1938) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215330812v3 : LeafCertificates.Entry :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,3,false,3,LeafCertificates.tail PortBatch.entry215330812.tree 3 false g1987 22 3
    (by exact @PortBatch.case215330812) (by exact @boundg1987) (by decide) {3,2,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1992 : Universal (edge g1992) 12 :=
  by_window ([g1992p1] : List (Rule (edge g1992))).get 12 0 6 (by decide) (by decide)

theorem boundg1996 : Universal (edge g1996) 24 :=
  ScoreSeed.by_scores ([g1996p1, g1996p2] : List (Rule (edge g1996))).get 24 10 13 (by decide) middle272

theorem boundg2007 : Universal (edge g2007) 8 :=
  LeafCertificates.relabel g2007 g1778 ([4, 5, 6, 3, 0, 1, 2]).get false (by decide) (by decide) (by exact @boundg1778) (by decide)

theorem boundg2010 : Universal (edge g2010) 11 :=
  by_window ([g2010p0, g2010p4] : List (Rule (edge g2010))).get 11 4 0 (by decide) (by decide)

noncomputable def site215330812v14 : LeafCertificates.Entry :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,14,false,12,LeafCertificates.tail PortBatch.entry215330812.tree 14 false g2012 28 12
    (by exact @PortBatch.case215330812) (by exact @boundg2012) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215330812v15 : LeafCertificates.Entry :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,15,false,12,LeafCertificates.tail PortBatch.entry215330812.tree 15 false g2012 28 12
    (by exact @PortBatch.case215330812) (by exact @boundg2012) (by decide) {15,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2018 : Universal (edge g2018) 22 :=
  combine_pieces g2018 g2019 g26 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg2019) (by exact @boundg26) (by decide) (by decide)

theorem boundg2025 : Universal (edge g2025) 22 :=
  ScoreSeed.by_scores ([g2025p0, g2025p1] : List (Rule (edge g2025))).get 22 9 12 (by decide) middle274

theorem boundg2028 : Universal (edge g2028) 28 :=
  ScoreSeed.by_scores ([g2028p8, g2028p2] : List (Rule (edge g2028))).get 28 10 14 (by decide) middle275

theorem boundg2035 : Universal (edge g2035) 14 :=
  combine_pieces g2035 g2036 g253 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 6 (by exact @boundg2036) (by exact @boundg253) (by decide) (by decide)

noncomputable def site215330815v14 : LeafCertificates.Entry :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,14,false,12,LeafCertificates.tail PortBatch.entry215330815.tree 14 false g2038 28 12
    (by exact @PortBatch.case215330815) (by exact @boundg2038) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215330815v15 : LeafCertificates.Entry :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,15,false,12,LeafCertificates.tail PortBatch.entry215330815.tree 15 false g2038 28 12
    (by exact @PortBatch.case215330815) (by exact @boundg2038) (by decide) {15,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2046 : Universal (edge g2046) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2046))).get ([a80] : List (PortOrder.Rule (edge g2046))).get 24 12 (by decide) (by decide) (by decide)

def g2048p1 : Rule (edge g2048) :=
  labelled_rule g2048 g3 g2049 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg2049) (by decide) (by decide)

theorem boundg2052 : Universal (edge g2052) 22 :=
  combine_pieces g2052 g2053 g92 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inl 9, .inl 10, .inl 11]).get
    22 4 (by exact @boundg2053) (by exact @boundg92) (by decide) (by decide)

theorem boundg2056 : Universal (edge g2056) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2056))).get ([a82] : List (PortOrder.Rule (edge g2056))).get 24 12 (by decide) (by decide) (by decide)

noncomputable def site224619413v11 : LeafCertificates.Entry :=
  ⟨"c16-224619413",PortBatch.entry224619413.tree,11,false,12,LeafCertificates.tail PortBatch.entry224619413.tree 11 false g2059 28 12
    (by exact @PortBatch.case224619413) (by exact @boundg2059) (by decide) {11,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224619413v12 : LeafCertificates.Entry :=
  ⟨"c16-224619413",PortBatch.entry224619413.tree,12,false,12,LeafCertificates.tail PortBatch.entry224619413.tree 12 false g2059 28 12
    (by exact @PortBatch.case224619413) (by exact @boundg2059) (by decide) {12,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2062 : Universal (edge g2062) 24 :=
  combine_pieces g2062 g2063 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    24 2 (by exact @boundg2063) (by exact @boundg24) (by decide) (by decide)

theorem boundg2065 : Universal (edge g2065) 28 :=
  by_window ([g2065p0] : List (Rule (edge g2065))).get 28 14 0 (by decide) (by decide)

theorem boundg2069 : Universal (edge g2069) 22 :=
  LeafCertificates.relabel g2069 g1987 ([7, 0, 3, 4, 5, 1, 2, 6, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg1987) (by decide)

noncomputable def site224619416v3 : LeafCertificates.Entry :=
  ⟨"c16-224619416",PortBatch.entry224619416.tree,3,false,12,LeafCertificates.tail PortBatch.entry224619416.tree 3 false g2070 28 12
    (by exact @PortBatch.case224619416) (by exact @boundg2070) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224619416v4 : LeafCertificates.Entry :=
  ⟨"c16-224619416",PortBatch.entry224619416.tree,4,false,12,LeafCertificates.tail PortBatch.entry224619416.tree 4 false g2070 28 12
    (by exact @PortBatch.case224619416) (by exact @boundg2070) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224619416v5 : LeafCertificates.Entry :=
  ⟨"c16-224619416",PortBatch.entry224619416.tree,5,false,12,LeafCertificates.tail PortBatch.entry224619416.tree 5 false g2070 28 12
    (by exact @PortBatch.case224619416) (by exact @boundg2070) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2074 : Universal (edge g2074) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2074))).get ([a86] : List (PortOrder.Rule (edge g2074))).get 24 12 (by decide) (by decide) (by decide)

def g2076p1 : Rule (edge g2076) :=
  labelled_rule g2076 g3 g2077 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg2077) (by decide) (by decide)

theorem boundg2083 : Universal (edge g2083) 9 :=
  LeafCertificates.relabel g2083 g1557 ([0, 6, 5, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg1557) (by decide)

theorem boundg2084 : Universal (edge g2084) 28 :=
  by_window ([g2084p0] : List (Rule (edge g2084))).get 28 14 0 (by decide) (by decide)

theorem boundg2088 : Universal (edge g2088) 22 :=
  combine_pieces g2088 g2089 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg2089) (by exact @boundg26) (by decide) (by decide)

noncomputable def a91 : PortOrder.Rule (edge g2094) :=
  PortOrder.labelled g2094 (PortOrder.four 0 2 9 0) (PortOrder.four 0 2 11 0) (PortOrder.four 0 11 11 0)
    (PortOrder.forests g3 g45 g2095 g3) (PortOrder.four_bounds g3 g45 g2095 g3 (by exact @boundg3) (by exact @boundg45) (by exact @boundg2095) (by exact @boundg3))
    a91roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2094.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g45 g2095 g3) p)) (a91roles e.1) (a91roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g2096p1 : Rule (edge g2096) :=
  labelled_rule g2096 g3 g2097 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg2097) (by decide) (by decide)

theorem boundg2100 : Universal (edge g2100) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2100))).get ([a92] : List (PortOrder.Rule (edge g2100))).get 24 12 (by decide) (by decide) (by decide)

theorem boundg2103 : Universal (edge g2103) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2103))).get ([a93] : List (PortOrder.Rule (edge g2103))).get 26 13 (by decide) (by decide) (by decide)

def g2106p0 : Rule (edge g2106) :=
  labelled_rule g2106 g2107 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg2107) (by exact @boundg3) (by decide) (by decide)

noncomputable def site224681309v12 : LeafCertificates.Entry :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,12,false,3,LeafCertificates.tail PortBatch.entry224681309.tree 12 false g2108 22 3
    (by exact @PortBatch.case224681309) (by exact @boundg2108) (by decide) {12,0,13,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681309v13 : LeafCertificates.Entry :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,13,true,12,LeafCertificates.tail PortBatch.entry224681309.tree 13 true g2059 28 12
    (by exact @PortBatch.case224681309) (by exact @boundg2059) (by decide) {13,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681309v14 : LeafCertificates.Entry :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,14,true,12,LeafCertificates.tail PortBatch.entry224681309.tree 14 true g2059 28 12
    (by exact @PortBatch.case224681309) (by exact @boundg2059) (by decide) {14,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681309v15 : LeafCertificates.Entry :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,15,true,12,LeafCertificates.tail PortBatch.entry224681309.tree 15 true g2059 28 12
    (by exact @PortBatch.case224681309) (by exact @boundg2059) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681313v2 : LeafCertificates.Entry :=
  ⟨"c16-224681313",PortBatch.entry224681313.tree,2,true,3,LeafCertificates.tail PortBatch.entry224681313.tree 2 true g2113 22 3
    (by exact @PortBatch.case224681313) (by exact @boundg2113) (by decide) {2,1,3,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681313v6 : LeafCertificates.Entry :=
  ⟨"c16-224681313",PortBatch.entry224681313.tree,6,true,6,LeafCertificates.tail PortBatch.entry224681313.tree 6 true g2119 24 6
    (by exact @PortBatch.case224681313) (by exact @boundg2119) (by decide) {6,1,7,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2121p1 : Rule (edge g2121) :=
  labelled_rule g2121 g3 g2122 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg2122) (by decide) (by decide)

theorem boundg2125 : Universal (edge g2125) 14 :=
  LeafCertificates.relabel g2125 g2107 ([0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @boundg2107) (by decide)

theorem boundg2130 : Universal (edge g2130) 11 :=
  combine_pieces g2130 g593 g2131 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 7 (by exact @boundg593) (by exact @boundg2131) (by decide) (by decide)

noncomputable def site303733016v3 : LeafCertificates.Entry :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,3,true,3,LeafCertificates.tail PortBatch.entry303733016.tree 3 true g2137 20 3
    (by exact @PortBatch.case303733016) (by exact @boundg2137) (by decide) {3,2,4}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2140 : Universal (edge g2140) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2140))).get ([a97] : List (PortOrder.Rule (edge g2140))).get 28 14 (by decide) (by decide) (by decide)

def g2145p3 : Rule (edge g2145) :=
  labelled_rule g2145 g2146 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg2146) (by exact @boundg3) (by decide) (by decide)

theorem boundg2153 : Universal (edge g2153) 8 :=
  LeafCertificates.relabel g2153 g1430 ([2, 3, 1, 0, 4]).get false (by decide) (by decide) (by exact @boundg1430) (by decide)

theorem boundg2154 : Universal (edge g2154) 28 :=
  ScoreSeed.by_scores ([g2154p8, g2154p2] : List (Rule (edge g2154))).get 28 13 16 (by decide) middle280

theorem boundg2163 : Universal (edge g2163) 14 :=
  LeafCertificates.relabel g2163 g2036 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2036) (by decide)

theorem boundg2166 : Universal (edge g2166) 14 :=
  LeafCertificates.relabel g2166 g2097 ([9, 8, 7, 0, 10, 11, 12, 13, 2, 1, 3, 4, 6, 5]).get false (by decide) (by decide) (by exact @boundg2097) (by decide)

noncomputable def site303733019v3 : LeafCertificates.Entry :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,3,true,3,LeafCertificates.tail PortBatch.entry303733019.tree 3 true g2172 20 3
    (by exact @PortBatch.case303733019) (by exact @boundg2172) (by decide) {3,2,4}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2176 : Universal (edge g2176) 13 :=
  LeafCertificates.relabel g2176 g2146 ([2, 1, 0, 7, 8, 9, 10, 4, 3, 5, 6]).get false (by decide) (by decide) (by exact @boundg2146) (by decide)

noncomputable def site303733019v8 : LeafCertificates.Entry :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,8,true,0,LeafCertificates.tail PortBatch.entry303733019.tree 8 true g2177 16 0
    (by exact @PortBatch.case303733019) (by exact @boundg2177) (by decide) {8,0,9,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2179p8 : Rule (edge g2179) :=
  labelled_rule g2179 g2180 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg2180) (by exact @boundg3) (by decide) (by decide)

theorem boundg2188 : Universal (edge g2188) 14 :=
  combine_pieces g2188 g2156 g2189 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 6 (by exact @boundg2156) (by exact @boundg2189) (by decide) (by decide)

theorem boundg2191 : Universal (edge g2191) 18 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2191))).get ([a100] : List (PortOrder.Rule (edge g2191))).get 18 9 (by decide) (by decide) (by decide)

theorem boundg2193 : Universal (edge g2193) 19 :=
  combine_pieces g2193 g2194 g9 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 10 (by exact @boundg2194) (by exact @boundg9) (by decide) (by decide)

noncomputable def site313765118v2 : LeafCertificates.Entry :=
  ⟨"c16-313765118",PortBatch.entry313765118.tree,2,true,0,LeafCertificates.tail PortBatch.entry313765118.tree 2 true g2196 17 0
    (by exact @PortBatch.case313765118) (by exact @boundg2196) (by decide) {2,1,3,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site313765118v3 : LeafCertificates.Entry :=
  ⟨"c16-313765118",PortBatch.entry313765118.tree,3,false,3,LeafCertificates.tail PortBatch.entry313765118.tree 3 false g2198 22 3
    (by exact @PortBatch.case313765118) (by exact @boundg2198) (by decide) {3,2,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2201 : Universal (edge g2201) 22 :=
  LeafCertificates.relabel g2201 g2198 ([0, 1, 2, 6, 7, 8, 9, 3, 4, 5, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg2198) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
