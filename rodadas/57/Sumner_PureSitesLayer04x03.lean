import Sumner_LeafCertificates
import Sumner_PureSites03
import Sumner_PureSitesLayer01x01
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
import Sumner_PureSitesLayer01x15
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer03x03
import Sumner_PureSitesLayer03x04

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg1484 : Universal (edge g1484) 7 :=
  combine_pieces g1484 g1485 g1103 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3]).get
    3 4 (by exact @boundg1485) (by exact @boundg1103) (by decide) (by decide)

noncomputable def a27 : PortOrder.Rule (edge g1502) :=
  PortOrder.labelled g1502 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 13 11 0)
    (PortOrder.forests g3 g1103 g1323 g3) (PortOrder.four_bounds g3 g1103 g1323 g3 (by exact @boundg3) (by exact @boundg1103) (by exact @boundg1323) (by exact @boundg3))
    a27roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1502.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1103 g1323 g3) p)) (a27roles e.1) (a27roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1514 : Universal (edge g1514) 5 :=
  LeafCertificates.relabel g1514 g1376 ([4, 3, 0, 1, 2]).get false (by decide) (by decide) (by exact @boundg1376) (by decide)

theorem boundg1515 : Universal (edge g1515) 17 :=
  combine_pieces g1515 g1326 g1516 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg1326) (by exact @boundg1516) (by decide) (by decide)

theorem boundg1541 : Universal (edge g1541) 17 :=
  combine_pieces g1541 g2 g1542 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg2) (by exact @boundg1542) (by decide) (by decide)

noncomputable def site125394025v0 : LeafCertificates.Entry :=
  ⟨"c16-125394025",PortBatch.entry125394025.tree,0,true,0,LeafCertificates.tail PortBatch.entry125394025.tree 0 true g1566 17 0
    (by exact @PortBatch.case125394025) (by exact @boundg1566) (by decide) {0,1,6,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1574 : Universal (edge g1574) 9 :=
  combine_pieces g1574 g1333 g1103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    5 4 (by exact @boundg1333) (by exact @boundg1103) (by decide) (by decide)

theorem boundg1614 : Universal (edge g1614) 16 :=
  combine_pieces g1614 g2 g1615 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg2) (by exact @boundg1615) (by decide) (by decide)

def g1620p6 : Rule (edge g1620) :=
  labelled_rule g1620 g3 g1622 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg1622) (by decide) (by decide)

def g1634p6 : Rule (edge g1634) :=
  labelled_rule g1634 g3 g1635 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg1635) (by decide) (by decide)

noncomputable def a31 : PortOrder.Rule (edge g1653) :=
  PortOrder.labelled g1653 (PortOrder.four 3 0 10 0) (PortOrder.four 3 0 12 0) (PortOrder.four 13 0 12 0)
    (PortOrder.forests g1485 g3 g1468 g3) (PortOrder.four_bounds g1485 g3 g1468 g3 (by exact @boundg1485) (by exact @boundg3) (by exact @boundg1468) (by exact @boundg3))
    a31roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1653.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1485 g3 g1468 g3) p)) (a31roles e.1) (a31roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1660 : Universal (edge g1660) 6 :=
  LeafCertificates.relabel g1660 g1383 ([1, 2, 3, 4, 5, 0]).get false (by decide) (by decide) (by exact @boundg1383) (by decide)

def g1667p0 : Rule (edge g1667) :=
  labelled_rule g1667 g1669 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg1669) (by exact @boundg3) (by decide) (by decide)

def g1667p6 : Rule (edge g1667) :=
  labelled_rule g1667 g3 g1671 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1671) (by decide) (by decide)

def g1673p6 : Rule (edge g1673) :=
  labelled_rule g1673 g3 g1677 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1677) (by decide) (by decide)

theorem boundg1686 : Universal (edge g1686) 9 :=
  combine_pieces g1686 g1373 g1485 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    7 3 (by exact @boundg1373) (by exact @boundg1485) (by decide) (by decide)

noncomputable def a33 : PortOrder.Rule (edge g1689) :=
  PortOrder.labelled g1689 (PortOrder.four 3 0 10 0) (PortOrder.four 3 0 12 0) (PortOrder.four 13 0 12 0)
    (PortOrder.forests g1485 g3 g1516 g3) (PortOrder.four_bounds g1485 g3 g1516 g3 (by exact @boundg1485) (by exact @boundg3) (by exact @boundg1516) (by exact @boundg3))
    a33roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1689.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1485 g3 g1516 g3) p)) (a33roles e.1) (a33roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site125394306v11 : LeafCertificates.Entry :=
  ⟨"c16-125394306",PortBatch.entry125394306.tree,11,false,0,LeafCertificates.tail PortBatch.entry125394306.tree 11 false g1696 16 0
    (by exact @PortBatch.case125394306) (by exact @boundg1696) (by decide) {11,0,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1700 : Universal (edge g1700) 18 :=
  LeafCertificates.relabel g1700 g1282 ([0, 1, 2, 3, 4, 8, 7, 6, 5, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg1282) (by decide)

def g1702p1 : Rule (edge g1702) :=
  labelled_rule g1702 g3 g1703 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg1703) (by decide) (by decide)

noncomputable def a34 : PortOrder.Rule (edge g1706) :=
  PortOrder.labelled g1706 (PortOrder.four 0 4 6 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests g3 g14 g1707 g3) (PortOrder.four_bounds g3 g14 g1707 g3 (by exact @boundg3) (by exact @boundg14) (by exact @boundg1707) (by exact @boundg3))
    a34roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1706.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g14 g1707 g3) p)) (a34roles e.1) (a34roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site125432633v6 : LeafCertificates.Entry :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,6,false,3,LeafCertificates.tail PortBatch.entry125432633.tree 6 false g1713 20 3
    (by exact @PortBatch.case125432633) (by exact @boundg1713) (by decide) {6,0,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def a36 : PortOrder.Rule (edge g1717) :=
  PortOrder.labelled g1717 (PortOrder.four 0 4 8 0) (PortOrder.four 0 4 9 0) (PortOrder.four 0 12 9 0)
    (PortOrder.forests g3 g1288 g1718 g3) (PortOrder.four_bounds g3 g1288 g1718 g3 (by exact @boundg3) (by exact @boundg1288) (by exact @boundg1718) (by exact @boundg3))
    a36roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1717.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1288 g1718 g3) p)) (a36roles e.1) (a36roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a37 : PortOrder.Rule (edge g1719) :=
  PortOrder.labelled g1719 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 13 11 0)
    (PortOrder.forests g3 g1288 g1720 g3) (PortOrder.four_bounds g3 g1288 g1720 g3 (by exact @boundg3) (by exact @boundg1288) (by exact @boundg1720) (by exact @boundg3))
    a37roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1719.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1288 g1720 g3) p)) (a37roles e.1) (a37roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1723 : Universal (edge g1723) 20 :=
  combine_pieces g1723 g19 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    20 4 (by exact @boundg19) (by exact @boundg1288) (by decide) (by decide)

theorem boundg1729 : Universal (edge g1729) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1729))).get ([a39] : List (PortOrder.Rule (edge g1729))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg1733 : Universal (edge g1733) 10 :=
  combine_pieces g1733 g1734 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @boundg1734) (by exact @boundg1288) (by decide) (by decide)

def g1739p2 : Rule (edge g1739) :=
  labelled_rule g1739 g1735 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg1735) (by exact @boundg45) (by decide) (by decide)

def g1739p4 : Rule (edge g1739) :=
  labelled_rule g1739 g1740 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    6 0 (by exact @boundg1740) (by exact @boundg3) (by decide) (by decide)

noncomputable def a41 : PortOrder.Rule (edge g1737) :=
  PortOrder.labelled g1737 (PortOrder.four 4 0 6 0) (PortOrder.four 4 0 8 0) (PortOrder.four 10 0 8 0)
    (PortOrder.forests g1735 g3 g1707 g3) (PortOrder.four_bounds g1735 g3 g1707 g3 (by exact @boundg1735) (by exact @boundg3) (by exact @boundg1707) (by exact @boundg3))
    a41roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1737.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1735 g3 g1707 g3) p)) (a41roles e.1) (a41roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g1745p4 : Rule (edge g1745) :=
  labelled_rule g1745 g3 g1746 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg1746) (by decide) (by decide)

def g1745p3 : Rule (edge g1745) :=
  labelled_rule g1745 g1735 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @boundg1735) (by exact @boundg23) (by decide) (by decide)

noncomputable def a43 : PortOrder.Rule (edge g1747) :=
  PortOrder.labelled g1747 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 9 0) (PortOrder.four 0 13 9 0)
    (PortOrder.forests g3 g1288 g1748 g3) (PortOrder.four_bounds g3 g1288 g1748 g3 (by exact @boundg3) (by exact @boundg1288) (by exact @boundg1748) (by exact @boundg3))
    a43roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1747.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1288 g1748 g3) p)) (a43roles e.1) (a43roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1749 : Universal (edge g1749) 9 :=
  LeafCertificates.relabel g1749 g1748 ([3, 2, 1, 0, 6, 5, 4, 8, 7]).get true (by decide) (by decide) (by exact @boundg1748) (by decide)

noncomputable def a45 : PortOrder.Rule (edge g1752) :=
  PortOrder.labelled g1752 (PortOrder.four 0 4 8 0) (PortOrder.four 0 4 9 0) (PortOrder.four 0 12 9 0)
    (PortOrder.forests g3 g1288 g1753 g3) (PortOrder.four_bounds g3 g1288 g1753 g3 (by exact @boundg3) (by exact @boundg1288) (by exact @boundg1753) (by exact @boundg3))
    a45roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1752.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1288 g1753 g3) p)) (a45roles e.1) (a45roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a46 : PortOrder.Rule (edge g1754) :=
  PortOrder.labelled g1754 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 13 11 0)
    (PortOrder.forests g3 g1288 g1755 g3) (PortOrder.four_bounds g3 g1288 g1755 g3 (by exact @boundg3) (by exact @boundg1288) (by exact @boundg1755) (by exact @boundg3))
    a46roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1754.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1288 g1755 g3) p)) (a46roles e.1) (a46roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g1757p6 : Rule (edge g1757) :=
  labelled_rule g1757 g1735 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 10 (by exact @boundg1735) (by exact @boundg21) (by decide) (by decide)

noncomputable def a47 : PortOrder.Rule (edge g1757) :=
  PortOrder.labelled g1757 (PortOrder.four 4 0 5 0) (PortOrder.four 4 0 8 0) (PortOrder.four 9 0 8 0)
    (PortOrder.forests g1735 g3 g5 g3) (PortOrder.four_bounds g1735 g3 g5 g3 (by exact @boundg1735) (by exact @boundg3) (by exact @boundg5) (by exact @boundg3))
    a47roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1757.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1735 g3 g5 g3) p)) (a47roles e.1) (a47roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a48 : PortOrder.Rule (edge g1767) :=
  PortOrder.labelled g1767 (PortOrder.four 4 0 9 0) (PortOrder.four 4 0 11 0) (PortOrder.four 13 0 11 0)
    (PortOrder.forests g1735 g3 g1720 g3) (PortOrder.four_bounds g1735 g3 g1720 g3 (by exact @boundg1735) (by exact @boundg3) (by exact @boundg1720) (by exact @boundg3))
    a48roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1767.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1735 g3 g1720 g3) p)) (a48roles e.1) (a48roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a49 : PortOrder.Rule (edge g1767) :=
  PortOrder.labelled g1767 (PortOrder.four 0 3 10 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g3 g92 g1768 g3) (PortOrder.four_bounds g3 g92 g1768 g3 (by exact @boundg3) (by exact @boundg92) (by exact @boundg1768) (by exact @boundg3))
    a49roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1767.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g92 g1768 g3) p)) (a49roles e.1) (a49roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site206679362v1 : LeafCertificates.Entry :=
  ⟨"c16-206679362",PortBatch.entry206679362.tree,1,true,0,LeafCertificates.tail PortBatch.entry206679362.tree 1 true g1769 18 0
    (by exact @PortBatch.case206679362) (by exact @boundg1769) (by decide) {1,0,2,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1778p4 : Rule (edge g1778) :=
  labelled_rule g1778 g1779 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    6 0 (by exact @boundg1779) (by exact @boundg3) (by decide) (by decide)

noncomputable def a51 : PortOrder.Rule (edge g1776) :=
  PortOrder.labelled g1776 (PortOrder.four 4 0 6 0) (PortOrder.four 4 0 8 0) (PortOrder.four 10 0 8 0)
    (PortOrder.forests g193 g3 g1707 g3) (PortOrder.four_bounds g193 g3 g1707 g3 (by exact @boundg193) (by exact @boundg3) (by exact @boundg1707) (by exact @boundg3))
    a51roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1776.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g193 g3 g1707 g3) p)) (a51roles e.1) (a51roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1783 : Universal (edge g1783) 11 :=
  by_window ([g1783p4, g1783p0] : List (Rule (edge g1783))).get 11 0 4 (by decide) (by decide)

noncomputable def a53 : PortOrder.Rule (edge g1785) :=
  PortOrder.labelled g1785 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 9 0) (PortOrder.four 0 13 9 0)
    (PortOrder.forests g3 g1288 g1786 g3) (PortOrder.four_bounds g3 g1288 g1786 g3 (by exact @boundg3) (by exact @boundg1288) (by exact @boundg1786) (by exact @boundg3))
    a53roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1785.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1288 g1786 g3) p)) (a53roles e.1) (a53roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1797 : Universal (edge g1797) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1797))).get ([a56, a57] : List (PortOrder.Rule (edge g1797))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg1805 : Universal (edge g1805) 20 :=
  LeafCertificates.relabel g1805 g1713 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 8, 7, 6, 9]).get true (by decide) (by decide) (by exact @boundg1713) (by decide)

theorem boundg1806 : Universal (edge g1806) 18 :=
  LeafCertificates.relabel g1806 g1769 ([0, 10, 6, 7, 8, 9, 2, 3, 4, 5, 1, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg1769) (by decide)

theorem boundg1809 : Universal (edge g1809) 10 :=
  LeafCertificates.relabel g1809 g1703 ([7, 6, 5, 0, 9, 8, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @boundg1703) (by decide)

theorem boundg1812 : Universal (edge g1812) 8 :=
  LeafCertificates.relabel g1812 g1707 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg1707) (by decide)

theorem boundg1819 : Universal (edge g1819) 20 :=
  by_window ([g1819p0] : List (Rule (edge g1819))).get 20 10 0 (by decide) (by decide)

noncomputable def a61 : PortOrder.Rule (edge g1827) :=
  PortOrder.labelled g1827 (PortOrder.four 0 9 4 0) (PortOrder.four 0 11 4 0) (PortOrder.four 0 11 13 0)
    (PortOrder.forests g3 g1828 g193 g3) (PortOrder.four_bounds g3 g1828 g193 g3 (by exact @boundg3) (by exact @boundg1828) (by exact @boundg193) (by exact @boundg3))
    a61roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1827.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1828 g193 g3) p)) (a61roles e.1) (a61roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1837 : Universal (edge g1837) 10 :=
  combine_pieces g1837 g1838 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @boundg1838) (by exact @boundg69) (by decide) (by decide)

theorem boundg1842 : Universal (edge g1842) 4 :=
  LeafCertificates.relabel g1842 g1735 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @boundg1735) (by decide)

theorem boundg1859 : Universal (edge g1859) 11 :=
  combine_pieces g1859 g1860 g92 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    10 4 (by exact @boundg1860) (by exact @boundg92) (by decide) (by decide)

theorem boundg1871 : Universal (edge g1871) 9 :=
  combine_pieces g1871 g1838 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    8 3 (by exact @boundg1838) (by exact @boundg44) (by decide) (by decide)

theorem boundg1875 : Universal (edge g1875) 10 :=
  combine_pieces g1875 g1838 g52 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    8 4 (by exact @boundg1838) (by exact @boundg52) (by decide) (by decide)

theorem boundg1880 : Universal (edge g1880) 11 :=
  combine_pieces g1880 g1860 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @boundg1860) (by exact @boundg69) (by decide) (by decide)

theorem boundg1882 : Universal (edge g1882) 7 :=
  LeafCertificates.relabel g1882 g1069 ([5, 2, 1, 0, 3, 4]).get true (by decide) (by decide) (by exact @boundg1069) (by decide)

theorem boundg1894 : Universal (edge g1894) 10 :=
  combine_pieces g1894 g1838 g78 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    8 4 (by exact @boundg1838) (by exact @boundg78) (by decide) (by decide)

def g1893p2 : Rule (edge g1893) :=
  labelled_rule g1893 g1895 g253 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @boundg1895) (by exact @boundg253) (by decide) (by decide)

theorem boundg1901 : Universal (edge g1901) 5 :=
  LeafCertificates.relabel g1901 g1034 ([3, 0, 1, 2, 4]).get true (by decide) (by decide) (by exact @boundg1034) (by decide)

theorem boundg1905 : Universal (edge g1905) 6 :=
  LeafCertificates.relabel g1905 g1740 ([0, 1, 2, 3, 5, 4]).get false (by decide) (by decide) (by exact @boundg1740) (by decide)

noncomputable def a63 : PortOrder.Rule (edge g1906) :=
  PortOrder.labelled g1906 (PortOrder.four 0 3 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g3 g92 g1907 g3) (PortOrder.four_bounds g3 g92 g1907 g3 (by exact @boundg3) (by exact @boundg92) (by exact @boundg1907) (by exact @boundg3))
    a63roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1906.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g92 g1907 g3) p)) (a63roles e.1) (a63roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1912 : Universal (edge g1912) 15 :=
  combine_pieces g1912 g1913 g1914 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    12 8 (by exact @boundg1913) (by exact @boundg1914) (by decide) (by decide)

theorem boundg1917 : Universal (edge g1917) 15 :=
  combine_pieces g1917 g1908 g1918 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 8 (by exact @boundg1908) (by exact @boundg1918) (by decide) (by decide)

theorem boundg1920 : Universal (edge g1920) 13 :=
  ScoreSeed.by_scores ([g1920p1, g1920p2] : List (Rule (edge g1920))).get 13 6 6 (by decide) middle264

noncomputable def a66 : PortOrder.Rule (edge g1929) :=
  PortOrder.labelled g1929 (PortOrder.four 2 0 8 0) (PortOrder.four 2 0 9 0) (PortOrder.four 10 0 9 0)
    (PortOrder.forests g38 g3 g1931 g3) (PortOrder.four_bounds g38 g3 g1931 g3 (by exact @boundg38) (by exact @boundg3) (by exact @boundg1931) (by exact @boundg3))
    a66roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1929.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g38 g3 g1931 g3) p)) (a66roles e.1) (a66roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g1932p1 : Rule (edge g1932) :=
  labelled_rule g1932 g1933 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg1933) (by exact @boundg3) (by decide) (by decide)

theorem boundg1935 : Universal (edge g1935) 16 :=
  combine_pieces g1935 g1936 g1937 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    16 6 (by exact @boundg1936) (by exact @boundg1937) (by decide) (by decide)

def g1938p1 : Rule (edge g1938) :=
  labelled_rule g1938 g1939 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg1939) (by exact @boundg3) (by decide) (by decide)

def g1944p0 : Rule (edge g1944) :=
  labelled_rule g1944 g13 g1945 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg13) (by exact @boundg1945) (by decide) (by decide)

noncomputable def a68 : PortOrder.Rule (edge g1947) :=
  PortOrder.labelled g1947 (PortOrder.four 0 3 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0)
    (PortOrder.forests g3 g92 g1949 g3) (PortOrder.four_bounds g3 g92 g1949 g3 (by exact @boundg3) (by exact @boundg92) (by exact @boundg1949) (by exact @boundg3))
    a68roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1947.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g92 g1949 g3) p)) (a68roles e.1) (a68roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g1951p1 : Rule (edge g1951) :=
  labelled_rule g1951 g1952 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg1952) (by exact @boundg3) (by decide) (by decide)

def g1951p2 : Rule (edge g1951) :=
  labelled_rule g1951 g3 g1953 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg3) (by exact @boundg1953) (by decide) (by decide)

theorem boundg1957 : Universal (edge g1957) 15 :=
  combine_pieces g1957 g464 g1918 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @boundg464) (by exact @boundg1918) (by decide) (by decide)

def g1959p4 : Rule (edge g1959) :=
  labelled_rule g1959 g1961 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg1961) (by exact @boundg3) (by decide) (by decide)

theorem boundg1967 : Universal (edge g1967) 8 :=
  LeafCertificates.relabel g1967 g1918 ([5, 0, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @boundg1918) (by decide)

theorem boundg1970 : Universal (edge g1970) 11 :=
  combine_pieces g1970 g1926 g1971 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 6 (by exact @boundg1926) (by exact @boundg1971) (by decide) (by decide)

theorem boundg1981 : Universal (edge g1981) 12 :=
  by_window ([g1981p0, g1981p2] : List (Rule (edge g1981))).get 12 0 6 (by decide) (by decide)

noncomputable def site215330812v0 : LeafCertificates.Entry :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,0,true,2,LeafCertificates.tail PortBatch.entry215330812.tree 0 true g1983 19 2
    (by exact @PortBatch.case215330812) (by exact @boundg1983) (by decide) {0,1,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1984 : Universal (edge g1984) 17 :=
  combine_pieces g1984 g98 g1914 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 8 (by exact @boundg98) (by exact @boundg1914) (by decide) (by decide)

theorem boundg1985 : Universal (edge g1985) 20 :=
  combine_pieces g1985 g1986 g253 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 6 (by exact @boundg1986) (by exact @boundg253) (by decide) (by decide)

theorem boundg1988 : Universal (edge g1988) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1988))).get ([a71] : List (PortOrder.Rule (edge g1988))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg1993 : Universal (edge g1993) 6 :=
  LeafCertificates.relabel g1993 g1059 ([3, 1, 0, 2, 5, 4]).get true (by decide) (by decide) (by exact @boundg1059) (by decide)

theorem boundg1997 : Universal (edge g1997) 14 :=
  combine_pieces g1997 g1998 g1914 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 8 (by exact @boundg1998) (by exact @boundg1914) (by decide) (by decide)

def g1996p2 : Rule (edge g1996) :=
  labelled_rule g1996 g1999 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg1999) (by exact @boundg3) (by decide) (by decide)

def g2001p8 : Rule (edge g2001) :=
  labelled_rule g2001 g3 g2002 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg2002) (by decide) (by decide)

theorem boundg2011 : Universal (edge g2011) 7 :=
  LeafCertificates.relabel g2011 g1483 ([1, 0, 5, 4, 3, 2, 6]).get false (by decide) (by decide) (by exact @boundg1483) (by decide)

def g2012p8 : Rule (edge g2012) :=
  labelled_rule g2012 g3 g2013 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg2013) (by decide) (by decide)

noncomputable def site215330815v0 : LeafCertificates.Entry :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,0,true,3,LeafCertificates.tail PortBatch.entry215330815.tree 0 true g2014 20 3
    (by exact @PortBatch.case215330815) (by exact @boundg2014) (by decide) {0,1,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2015 : Universal (edge g2015) 17 :=
  combine_pieces g2015 g145 g1914 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 8 (by exact @boundg145) (by exact @boundg1914) (by decide) (by decide)

theorem boundg2016 : Universal (edge g2016) 20 :=
  combine_pieces g2016 g2017 g253 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 6 (by exact @boundg2017) (by exact @boundg253) (by decide) (by decide)

noncomputable def a76 : PortOrder.Rule (edge g2019) :=
  PortOrder.labelled g2019 (PortOrder.four 0 8 2 0) (PortOrder.four 0 10 2 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g3 g2020 g24 g3) (PortOrder.four_bounds g3 g2020 g24 g3 (by exact @boundg3) (by exact @boundg2020) (by exact @boundg24) (by exact @boundg3))
    a76roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2019.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2020 g24 g3) p)) (a76roles e.1) (a76roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g2025p0 : Rule (edge g2025) :=
  labelled_rule g2025 g2026 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg2026) (by exact @boundg3) (by decide) (by decide)

theorem boundg2027 : Universal (edge g2027) 13 :=
  combine_pieces g2027 g1326 g1914 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 8 (by exact @boundg1326) (by exact @boundg1914) (by decide) (by decide)

def g2028p8 : Rule (edge g2028) :=
  labelled_rule g2028 g3 g2029 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg2029) (by decide) (by decide)

theorem boundg2030 : Universal (edge g2030) 18 :=
  combine_pieces g2030 g2031 g253 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 6 (by exact @boundg2031) (by exact @boundg253) (by decide) (by decide)

theorem boundg2034 : Universal (edge g2034) 14 :=
  combine_pieces g2034 g21 g1914 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 8 (by exact @boundg21) (by exact @boundg1914) (by decide) (by decide)

def g2036p4 : Rule (edge g2036) :=
  labelled_rule g2036 g2037 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg2037) (by exact @boundg3) (by decide) (by decide)

def g2038p8 : Rule (edge g2038) :=
  labelled_rule g2038 g3 g2039 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg2039) (by decide) (by decide)

noncomputable def site224619413v0 : LeafCertificates.Entry :=
  ⟨"c16-224619413",PortBatch.entry224619413.tree,0,true,0,LeafCertificates.tail PortBatch.entry224619413.tree 0 true g2040 16 0
    (by exact @PortBatch.case224619413) (by exact @boundg2040) (by decide) {0,1,9,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2047 : Universal (edge g2047) 11 :=
  combine_pieces g2047 g1926 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 6 (by exact @boundg1926) (by exact @boundg101) (by decide) (by decide)

theorem boundg2051 : Universal (edge g2051) 6 :=
  LeafCertificates.relabel g2051 g1105 ([1, 2, 3, 4, 0, 5]).get false (by decide) (by decide) (by exact @boundg1105) (by decide)

noncomputable def a81 : PortOrder.Rule (edge g2053) :=
  PortOrder.labelled g2053 (PortOrder.four 0 7 3 0) (PortOrder.four 0 8 3 0) (PortOrder.four 0 8 10 0)
    (PortOrder.forests g3 g2054 g26 g3) (PortOrder.four_bounds g3 g2054 g26 g3 (by exact @boundg3) (by exact @boundg2054) (by exact @boundg26) (by exact @boundg3))
    a81roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2053.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2054 g26 g3) p)) (a81roles e.1) (a81roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2058 : Universal (edge g2058) 4 :=
  LeafCertificates.relabel g2058 g1288 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @boundg1288) (by decide)

noncomputable def a83 : PortOrder.Rule (edge g2059) :=
  PortOrder.labelled g2059 (PortOrder.four 0 10 3 0) (PortOrder.four 0 12 3 0) (PortOrder.four 0 12 13 0)
    (PortOrder.forests g3 g2060 g26 g3) (PortOrder.four_bounds g3 g2060 g26 g3 (by exact @boundg3) (by exact @boundg2060) (by exact @boundg26) (by exact @boundg3))
    a83roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2059.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2060 g26 g3) p)) (a83roles e.1) (a83roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a84 : PortOrder.Rule (edge g2063) :=
  PortOrder.labelled g2063 (PortOrder.four 0 8 3 0) (PortOrder.four 0 9 3 0) (PortOrder.four 0 9 11 0)
    (PortOrder.forests g3 g2064 g26 g3) (PortOrder.four_bounds g3 g2064 g26 g3 (by exact @boundg3) (by exact @boundg2064) (by exact @boundg26) (by exact @boundg3))
    a84roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2063.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2064 g26 g3) p)) (a84roles e.1) (a84roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2066 : Universal (edge g2066) 14 :=
  LeafCertificates.relabel g2066 g2039 ([2, 3, 4, 5, 6, 1, 0, 7, 8, 9, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg2039) (by decide)

noncomputable def site224619416v0 : LeafCertificates.Entry :=
  ⟨"c16-224619416",PortBatch.entry224619416.tree,0,true,0,LeafCertificates.tail PortBatch.entry224619416.tree 0 true g2067 16 0
    (by exact @PortBatch.case224619416) (by exact @boundg2067) (by decide) {0,1,9,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def a85 : PortOrder.Rule (edge g2070) :=
  PortOrder.labelled g2070 (PortOrder.four 0 11 2 0) (PortOrder.four 0 12 2 0) (PortOrder.four 0 12 13 0)
    (PortOrder.forests g3 g2071 g24 g3) (PortOrder.four_bounds g3 g2071 g24 g3 (by exact @boundg3) (by exact @boundg2071) (by exact @boundg24) (by exact @boundg3))
    a85roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2070.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2071 g24 g3) p)) (a85roles e.1) (a85roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2075 : Universal (edge g2075) 11 :=
  combine_pieces g2075 g1926 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 6 (by exact @boundg1926) (by exact @boundg11) (by decide) (by decide)

theorem boundg2085 : Universal (edge g2085) 14 :=
  LeafCertificates.relabel g2085 g2013 ([2, 3, 4, 5, 6, 1, 0, 7, 8, 9, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg2013) (by decide)

noncomputable def a89 : PortOrder.Rule (edge g2089) :=
  PortOrder.labelled g2089 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g3 g45 g2090 g3) (PortOrder.four_bounds g3 g45 g2090 g3 (by exact @boundg3) (by exact @boundg45) (by exact @boundg2090) (by exact @boundg3))
    a89roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2089.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g45 g2090 g3) p)) (a89roles e.1) (a89roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg2101 : Universal (edge g2101) 9 :=
  LeafCertificates.relabel g2101 g1931 ([1, 0, 6, 7, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg1931) (by decide)

theorem boundg2104 : Universal (edge g2104) 10 :=
  combine_pieces g2104 g2105 g92 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @boundg2105) (by exact @boundg92) (by decide) (by decide)

theorem boundg2109 : Universal (edge g2109) 22 :=
  by_window ([g2109p1] : List (Rule (edge g2109))).get 22 0 11 (by decide) (by decide)

theorem boundg2111 : Universal (edge g2111) 16 :=
  LeafCertificates.relabel g2111 g2067 ([0, 1, 2, 3, 4, 5, 6, 7, 13, 12, 14, 9, 8, 10, 11]).get false (by decide) (by decide) (by exact @boundg2067) (by decide)

theorem boundg2114 : Universal (edge g2114) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2114))).get ([a94] : List (PortOrder.Rule (edge g2114))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg2116 : Universal (edge g2116) 15 :=
  combine_pieces g2116 g2117 g2118 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 7 (by exact @boundg2117) (by exact @boundg2118) (by decide) (by decide)

theorem boundg2120 : Universal (edge g2120) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2120))).get ([a96] : List (PortOrder.Rule (edge g2120))).get 24 12 (by decide) (by decide) (by decide)

theorem boundg2126 : Universal (edge g2126) 15 :=
  combine_pieces g2126 g2127 g2057 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @boundg2127) (by exact @boundg2057) (by decide) (by decide)

theorem boundg2132 : Universal (edge g2132) 20 :=
  LeafCertificates.relabel g2132 g2014 ([6, 0, 1, 2, 3, 4, 5, 8, 7, 12, 13, 14, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg2014) (by decide)

noncomputable def site303733016v1 : LeafCertificates.Entry :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,1,true,2,LeafCertificates.tail PortBatch.entry303733016.tree 1 true g2133 19 2
    (by exact @PortBatch.case303733016) (by exact @boundg2133) (by decide) {1,0,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site303733016v2 : LeafCertificates.Entry :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,2,false,1,LeafCertificates.tail PortBatch.entry303733016.tree 2 false g2135 18 1
    (by exact @PortBatch.case303733016) (by exact @boundg2135) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2138 : Universal (edge g2138) 20 :=
  LeafCertificates.relabel g2138 g2017 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg2017) (by decide)

theorem boundg2141 : Universal (edge g2141) 13 :=
  combine_pieces g2141 g2142 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 6 (by exact @boundg2142) (by exact @boundg101) (by decide) (by decide)

theorem boundg2147 : Universal (edge g2147) 12 :=
  LeafCertificates.relabel g2147 g2142 ([2, 1, 0, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg2142) (by decide)

theorem boundg2150 : Universal (edge g2150) 14 :=
  combine_pieces g2150 g2151 g253 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 6 (by exact @boundg2151) (by exact @boundg253) (by decide) (by decide)

theorem boundg2155 : Universal (edge g2155) 15 :=
  combine_pieces g2155 g2156 g2157 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 7 (by exact @boundg2156) (by exact @boundg2157) (by decide) (by decide)

def g2154p2 : Rule (edge g2154) :=
  labelled_rule g2154 g3 g2158 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg3) (by exact @boundg2158) (by decide) (by decide)

theorem boundg2164 : Universal (edge g2164) 15 :=
  combine_pieces g2164 g117 g1326 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    12 8 (by exact @boundg117) (by exact @boundg1326) (by decide) (by decide)

noncomputable def site303733019v0 : LeafCertificates.Entry :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,0,false,2,LeafCertificates.tail PortBatch.entry303733019.tree 0 false g2167 19 2
    (by exact @PortBatch.case303733019) (by exact @boundg2167) (by decide) {0,1,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site303733019v1 : LeafCertificates.Entry :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,1,true,2,LeafCertificates.tail PortBatch.entry303733019.tree 1 true g2168 19 2
    (by exact @PortBatch.case303733019) (by exact @boundg2168) (by decide) {1,0,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site303733019v2 : LeafCertificates.Entry :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,2,false,1,LeafCertificates.tail PortBatch.entry303733019.tree 2 false g2170 18 1
    (by exact @PortBatch.case303733019) (by exact @boundg2170) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2173 : Universal (edge g2173) 20 :=
  LeafCertificates.relabel g2173 g1986 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg1986) (by decide)

theorem boundg2178 : Universal (edge g2178) 8 :=
  LeafCertificates.relabel g2178 g2057 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg2057) (by decide)

theorem boundg2181 : Universal (edge g2181) 7 :=
  LeafCertificates.relabel g2181 g2118 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg2118) (by decide)

def g2179p2 : Rule (edge g2179) :=
  labelled_rule g2179 g3 g2182 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg3) (by exact @boundg2182) (by decide) (by decide)

theorem boundg2192 : Universal (edge g2192) 6 :=
  LeafCertificates.relabel g2192 g1937 ([4, 1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg1937) (by decide)

def g2194p1 : Rule (edge g2194) :=
  labelled_rule g2194 g3 g2195 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg2195) (by decide) (by decide)

theorem boundg2197 : Universal (edge g2197) 10 :=
  LeafCertificates.relabel g2197 g2020 ([1, 0, 2, 3, 5, 4, 6, 7]).get false (by decide) (by decide) (by exact @boundg2020) (by decide)

theorem boundg2199 : Universal (edge g2199) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2199))).get ([a101] : List (PortOrder.Rule (edge g2199))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg2210 : Universal (edge g2210) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2210))).get ([a104] : List (PortOrder.Rule (edge g2210))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg2212 : Universal (edge g2212) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2212))).get ([a105] : List (PortOrder.Rule (edge g2212))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg2216 : Universal (edge g2216) 8 :=
  LeafCertificates.relabel g2216 g1895 ([2, 0, 1, 3, 4]).get true (by decide) (by decide) (by exact @boundg1895) (by decide)

theorem boundg2225 : Universal (edge g2225) 10 :=
  LeafCertificates.relabel g2225 g2105 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg2105) (by decide)

theorem boundg2226 : Universal (edge g2226) 4 :=
  LeafCertificates.relabel g2226 g1109 ([2, 1, 3, 0]).get false (by decide) (by decide) (by exact @boundg1109) (by decide)

theorem boundg2227 : Universal (edge g2227) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2227))).get ([a107] : List (PortOrder.Rule (edge g2227))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg2235 : Universal (edge g2235) 12 :=
  combine_pieces g2235 g2236 g593 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 6 (by exact @boundg2236) (by exact @boundg593) (by decide) (by decide)

theorem boundg2240 : Universal (edge g2240) 16 :=
  by_window ([g2240p2] : List (Rule (edge g2240))).get 16 0 8 (by decide) (by decide)

theorem boundg2242 : Universal (edge g2242) 20 :=
  combine_pieces g2242 g2243 g117 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 12 (by exact @boundg2243) (by exact @boundg117) (by decide) (by decide)

def g2254p1 : Rule (edge g2254) :=
  labelled_rule g2254 g3 g2256 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @boundg3) (by exact @boundg2256) (by decide) (by decide)

theorem boundg2260 : Universal (edge g2260) 18 :=
  by_window ([g2260p2] : List (Rule (edge g2260))).get 18 9 0 (by decide) (by decide)

theorem boundg2266 : Universal (edge g2266) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2266))).get ([a110] : List (PortOrder.Rule (edge g2266))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg2271 : Universal (edge g2271) 14 :=
  LeafCertificates.relabel g2271 g2243 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2243) (by decide)

noncomputable def site314128340v3 : LeafCertificates.Entry :=
  ⟨"c16-314128340",PortBatch.entry314128340.tree,3,true,3,LeafCertificates.tail PortBatch.entry314128340.tree 3 true g2273 22 3
    (by exact @PortBatch.case314128340) (by exact @boundg2273) (by decide) {3,2,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2282 : Universal (edge g2282) 12 :=
  LeafCertificates.relabel g2282 g1913 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg1913) (by decide)

theorem boundg2284 : Universal (edge g2284) 28 :=
  by_window ([g2284p2] : List (Rule (edge g2284))).get 28 0 14 (by decide) (by decide)

theorem boundg2298 : Universal (edge g2298) 15 :=
  LeafCertificates.relabel g2298 g2002 ([1, 0, 9, 8, 10, 11, 12, 13, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg2002) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
