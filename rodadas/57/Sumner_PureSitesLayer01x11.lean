import Sumner_LeafCertificates

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g1762 : Edges 7 := [(1,0), (1,2), (1,4), (3,2), (5,6)]

def g1763 : Edges 12 := [(2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,9), (8,7), (10,0), (10,11)]

def g1764 : Edges 8 := [(1,0), (2,1), (2,3), (2,5), (4,3), (6,0), (6,7)]

def g1765 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (11,12), (11,14), (13,12)]

def g1766 : Edges 14 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,9), (8,7), (10,11), (10,13), (12,11)]

def g1767 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (11,12), (13,12), (14,12)]

noncomputable def a48roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 9 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 9)⟩, .inr ⟨(true,false),(1 : Fin 9)⟩, .inr ⟨(true,false),(2 : Fin 9)⟩, .inr ⟨(true,false),(3 : Fin 9)⟩, .inr ⟨(true,false),(4 : Fin 9)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 9)⟩, .inr ⟨(true,false),(6 : Fin 9)⟩, .inr ⟨(true,false),(7 : Fin 9)⟩, .inr ⟨(true,false),(8 : Fin 9)⟩]).get

def g1768 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,9), (8,7)]

noncomputable def a49roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

def g1769 : Edges 15 := [(1,2), (3,2), (3,4), (3,5), (6,7), (6,10), (8,7), (9,7), (11,0), (11,12), (13,12), (13,14)]

def g1770 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (5,6), (5,9), (7,6), (8,6)]

def g1771 : Edges 15 := [(0,1), (3,2), (3,4), (3,5), (6,1), (6,7), (6,10), (8,7), (9,7), (11,0), (11,12), (13,12), (13,14)]

def g1772 : Edges 11 := [(0,1), (2,1), (2,3), (2,6), (4,3), (5,3), (7,0), (7,8), (9,8), (9,10)]

def g1773 : Edges 10 := [(0,1), (3,2), (4,2), (6,0), (6,7), (8,7), (8,9)]

def g1774 : Edges 6 := [(0,1), (2,0), (2,3), (4,3), (4,5)]

noncomputable def a50roles : Fin 11 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 5 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩]).get

def g1775 : Edges 15 := [(0,1), (2,1), (3,4), (3,5), (6,1), (6,7), (6,10), (8,7), (9,7), (11,0), (11,12), (13,12), (13,14)]

def g1776 : Edges 12 := [(0,1), (2,1), (3,1), (3,4), (3,7), (5,4), (6,4), (8,0), (8,9), (10,9), (10,11)]

def g1777 : Edges 11 := [(0,1), (2,1), (4,3), (5,3), (7,0), (7,8), (9,8), (9,10)]

def g1778 : Edges 7 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6)]

def g1779 : Edges 6 := [(0,1), (2,1), (3,0), (4,5)]

noncomputable def a51roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 6 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 6)⟩, .inr ⟨(true,false),(1 : Fin 6)⟩, .inr ⟨(true,false),(2 : Fin 6)⟩, .inr ⟨(true,false),(3 : Fin 6)⟩, .inr ⟨(true,false),(4 : Fin 6)⟩, .inr ⟨(true,false),(5 : Fin 6)⟩, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩]).get

def g1780 : Edges 15 := [(0,1), (2,1), (2,3), (6,1), (6,7), (6,10), (8,7), (9,7), (11,0), (11,12), (13,12), (13,14)]

def g1781 : Edges 13 := [(0,1), (2,1), (2,3), (4,1), (4,5), (4,8), (6,5), (7,5), (9,0), (9,10), (11,10), (11,12)]

def g1782 : Edges 12 := [(0,1), (2,1), (2,3), (5,4), (6,4), (8,0), (8,9), (10,9), (10,11)]

def g1783 : Edges 8 := [(0,1), (2,1), (2,3), (4,0), (4,5), (6,5), (6,7)]

def g1784 : Edges 7 := [(0,1), (2,1), (2,3), (5,4), (5,6)]

noncomputable def a52roles : Fin 13 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 7 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩]).get

def g1785 : Edges 15 := [(0,1), (2,1), (2,3), (4,3), (4,5), (6,1), (6,7), (6,10), (8,7), (9,7), (11,0), (11,12), (13,12), (13,14)]

def g1786 : Edges 9 := [(1,2), (3,2), (3,4), (5,0), (5,6), (7,6), (7,8)]

noncomputable def a53roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 9 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 9)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 9)⟩, .inr ⟨(true,false),(2 : Fin 9)⟩, .inr ⟨(true,false),(3 : Fin 9)⟩, .inr ⟨(true,false),(4 : Fin 9)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 9)⟩, .inr ⟨(true,false),(6 : Fin 9)⟩, .inr ⟨(true,false),(7 : Fin 9)⟩, .inr ⟨(true,false),(8 : Fin 9)⟩]).get

noncomputable def a54roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 9 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 9)⟩, .inr ⟨(true,false),(1 : Fin 9)⟩, .inr ⟨(true,false),(2 : Fin 9)⟩, .inr ⟨(true,false),(3 : Fin 9)⟩, .inr ⟨(true,false),(4 : Fin 9)⟩, .inr ⟨(true,false),(5 : Fin 9)⟩, .inr ⟨(true,false),(6 : Fin 9)⟩, .inr ⟨(true,false),(7 : Fin 9)⟩, .inr ⟨(true,false),(8 : Fin 9)⟩, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩]).get

def g1787 : Edges 15 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (8,7), (9,7), (11,0), (11,12), (13,12), (13,14)]

def g1788 : Edges 11 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,0), (7,8), (9,8), (9,10)]

def g1789 : Edges 10 := [(0,1), (2,1), (2,3), (6,0), (6,7), (8,7), (8,9)]

noncomputable def a55roles : Fin 11 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 5 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩]).get

def g1790 : Edges 15 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (7,10), (11,0), (11,12), (13,12), (13,14)]

def g1791 : Edges 13 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (7,8), (9,0), (9,10), (11,10), (11,12)]

noncomputable def middle251grade : Fin 13 → ℕ := ([0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g1792 : Edges 12 := [(1,2), (3,2), (3,4), (3,5), (6,7), (8,0), (8,9), (10,9), (10,11)]

def g1793 : Edges 12 := [(0,1), (3,2), (3,4), (3,5), (6,1), (6,7), (8,0), (8,9), (10,9), (10,11)]

def g1794 : Edges 15 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (7,8), (7,10), (9,8), (11,0), (11,12), (13,12), (13,14)]

def g1795 : Edges 14 := [(1,2), (3,2), (3,4), (3,5), (6,7), (6,9), (8,7), (10,0), (10,11), (12,11), (12,13)]

def g1796 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (5,6), (5,8), (7,6)]

def g1797 : Edges 15 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (7,8), (9,8), (10,8), (11,0), (11,12), (13,12), (13,14)]

noncomputable def a56roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 9 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 9)⟩, .inr ⟨(true,false),(1 : Fin 9)⟩, .inr ⟨(true,false),(2 : Fin 9)⟩, .inr ⟨(true,false),(3 : Fin 9)⟩, .inr ⟨(true,false),(4 : Fin 9)⟩, .inr ⟨(true,false),(5 : Fin 9)⟩, .inr ⟨(true,false),(6 : Fin 9)⟩, .inr ⟨(true,false),(7 : Fin 9)⟩, .inr ⟨(true,false),(8 : Fin 9)⟩, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩]).get

def g1798 : Edges 10 := [(1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9)]

noncomputable def a57roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 10)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

def g1799 : Edges 15 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (7,8), (7,11), (9,8), (10,8), (13,12), (13,14)]

def g1800 : Edges 12 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (7,8), (7,11), (9,8), (10,8)]

def g1801 : Edges 15 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (7,8), (7,11), (9,8), (10,8), (12,0), (13,14)]

def g1802 : Edges 13 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (7,8), (7,11), (9,8), (10,8), (12,0)]

def g1803 : Edges 15 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (7,8), (7,11), (9,8), (10,8), (12,0), (12,13)]

def g1804 : Edges 15 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (7,8), (7,11), (9,8), (10,8), (12,0), (12,13), (14,13)]

def g1805 : Edges 15 := [(0,1), (0,6), (2,1), (2,3), (4,3), (5,3), (7,6), (7,8), (7,9), (10,6), (11,12), (13,12), (13,14)]

def g1806 : Edges 15 := [(2,1), (2,3), (4,3), (5,3), (7,6), (7,8), (7,9), (10,6), (11,0), (11,12), (13,12), (13,14)]

def g1807 : Edges 15 := [(1,0), (1,6), (2,3), (4,3), (5,3), (7,6), (7,8), (7,9), (10,6), (11,0), (11,12), (13,12), (13,14)]

def g1808 : Edges 11 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,2), (7,0), (7,8), (9,8), (9,10)]

def g1809 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (5,1), (6,7), (8,7), (8,9)]

def g1810 : Edges 15 := [(1,0), (1,2), (1,6), (4,3), (5,3), (7,6), (7,8), (7,9), (10,6), (11,0), (11,12), (13,12), (13,14)]

def g1811 : Edges 12 := [(1,0), (1,2), (1,3), (4,3), (4,5), (4,6), (7,3), (8,0), (8,9), (10,9), (10,11)]

def g1812 : Edges 6 := [(2,1), (2,3), (2,4), (5,1)]

noncomputable def a58roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 6 4 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 6)⟩, .inr ⟨(false,true),(1 : Fin 6)⟩, .inr ⟨(false,true),(2 : Fin 6)⟩, .inr ⟨(false,true),(3 : Fin 6)⟩, .inr ⟨(false,true),(4 : Fin 6)⟩, .inr ⟨(false,true),(5 : Fin 6)⟩, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩]).get

def g1813 : Edges 15 := [(1,0), (1,2), (1,6), (3,2), (7,6), (7,8), (7,9), (10,6), (11,0), (11,12), (13,12), (13,14)]

def g1814 : Edges 13 := [(1,0), (1,2), (1,4), (3,2), (5,4), (5,6), (5,7), (8,4), (9,0), (9,10), (11,10), (11,12)]

def g1815 : Edges 7 := [(1,0), (3,2), (3,4), (3,5), (6,2)]

noncomputable def a59roles : Fin 13 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 7 4 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩]).get

def g1816 : Edges 15 := [(1,0), (1,2), (1,6), (3,2), (3,4), (5,4), (7,6), (7,8), (7,9), (10,6), (11,0), (11,12), (13,12), (13,14)]

def g1817 : Edges 14 := [(2,1), (2,3), (4,3), (6,5), (6,7), (6,8), (9,5), (10,0), (10,11), (12,11), (12,13)]

def g1818 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (5,4), (6,4), (7,8), (7,9), (11,0), (11,12), (13,12), (13,14)]

def g1819 : Edges 11 := [(1,0), (1,2), (3,2), (3,4), (5,4), (6,4), (7,0), (7,8), (9,8), (9,10)]

def g1820 : Edges 10 := [(0,1), (2,1), (2,3), (4,3), (5,3), (6,7), (8,7), (8,9)]

def g1821 : Edges 15 := [(1,0), (1,2), (1,7), (3,2), (3,4), (5,4), (6,4), (10,7), (11,0), (11,12), (13,12), (13,14)]

def g1822 : Edges 13 := [(1,0), (1,2), (1,7), (3,2), (3,4), (5,4), (6,4), (8,7), (9,0), (9,10), (11,10), (11,12)]

def g1823 : Edges 7 := [(1,0), (1,2), (3,2), (4,2), (6,5)]

noncomputable def a60roles : Fin 13 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 7 4 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩]).get

def g1824 : Edges 15 := [(1,0), (1,2), (1,7), (3,2), (3,4), (5,4), (6,4), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (13,14)]

def g1825 : Edges 14 := [(2,1), (2,3), (4,3), (5,3), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11), (12,13)]

def g1826 : Edges 9 := [(1,0), (1,2), (3,2), (4,2), (6,5), (6,7), (8,5)]

def g1827 : Edges 15 := [(1,0), (1,2), (1,7), (3,2), (3,4), (5,4), (6,4), (8,7), (8,9), (8,10), (11,0), (11,12), (13,12), (13,14)]

def g1828 : Edges 9 := [(1,0), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8)]

noncomputable def a61roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 9 4 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 9)⟩, .inr ⟨(false,true),(1 : Fin 9)⟩, .inr ⟨(false,true),(2 : Fin 9)⟩, .inr ⟨(false,true),(3 : Fin 9)⟩, .inr ⟨(false,true),(4 : Fin 9)⟩, .inr ⟨(false,true),(5 : Fin 9)⟩, .inr ⟨(false,true),(6 : Fin 9)⟩, .inr ⟨(false,true),(7 : Fin 9)⟩, .inr ⟨(false,true),(8 : Fin 9)⟩, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩]).get

def g1829 : Edges 15 := [(1,0), (1,2), (1,7), (3,2), (3,4), (5,4), (6,4), (8,7), (8,9), (8,10), (11,7), (13,12), (13,14)]

def g1830 : Edges 15 := [(1,0), (1,2), (1,7), (3,2), (3,4), (5,4), (6,4), (8,7), (8,9), (8,10), (11,7), (12,0), (13,14)]

def g1831 : Edges 13 := [(1,0), (1,2), (1,7), (3,2), (3,4), (5,4), (6,4), (8,7), (8,9), (8,10), (11,7), (12,0)]

def g1832 : Edges 7 := [(2,1), (2,3), (4,3), (5,3), (6,0)]

noncomputable def a62roles : Fin 13 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 7 4 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 7)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩]).get

def g1833 : Edges 15 := [(1,0), (1,2), (1,7), (3,2), (3,4), (5,4), (6,4), (8,7), (8,9), (8,10), (11,7), (12,0), (12,13)]

def g1834 : Edges 15 := [(1,0), (1,2), (1,7), (3,2), (3,4), (5,4), (6,4), (8,7), (8,9), (8,10), (11,7), (12,0), (12,13), (14,13)]

def g1835 : Edges 15 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (10,6), (11,12), (13,12), (14,12)]

def g1836 : Edges 11 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (10,6)]

noncomputable def middle252grade : Fin 11 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g1837 : Edges 10 := [(0,1), (1,2), (2,3), (2,4), (2,5), (6,7), (6,8)]

def g1838 : Edges 6 := [(0,1), (1,2), (2,3), (2,4), (2,5)]

def g1839 : Edges 10 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (9,6)]

def g1840 : Edges 8 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (7,6)]

def g1841 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (6,5)]

def g1842 : Edges 4 := [(0,1), (0,2), (3,2)]

def g1843 : Edges 15 := [(1,2), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (10,6), (11,0), (11,12), (13,12), (14,12)]

def g1844 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8), (9,5)]

def g1845 : Edges 5 := [(0,1), (1,2), (1,3), (1,4)]

def g1846 : Edges 15 := [(1,0), (1,2), (1,6), (2,3), (3,4), (3,5), (7,6), (7,8), (7,9), (10,6), (11,0), (11,12), (13,12), (14,12)]

noncomputable def middle253grade : Fin 15 → ℕ := ([0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g1847 : Edges 14 := [(1,2), (2,3), (2,4), (6,5), (6,7), (6,8), (9,5), (10,0), (10,11), (12,11), (13,11)]

def g1848 : Edges 9 := [(0,1), (1,2), (1,3), (5,4), (5,6), (5,7), (8,4)]

def g1849 : Edges 4 := [(0,1), (1,2), (1,3)]

def g1850 : Edges 14 := [(0,1), (0,5), (1,2), (2,3), (2,4), (6,5), (6,7), (6,8), (9,5), (10,11), (12,11), (13,11)]

def g1851 : Edges 10 := [(0,1), (0,5), (1,2), (2,3), (2,4), (6,5), (6,7), (6,8), (9,5)]

noncomputable def middle254grade : Fin 10 → ℕ := ([0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

def g1852 : Edges 9 := [(0,1), (1,2), (2,3), (2,4), (5,6), (5,7)]

def g1853 : Edges 5 := [(0,1), (1,2), (2,3), (2,4)]

def g1854 : Edges 9 := [(0,1), (0,5), (1,2), (2,3), (2,4), (8,5)]

def g1855 : Edges 7 := [(0,1), (0,5), (1,2), (2,3), (2,4), (6,5)]

def g1856 : Edges 6 := [(0,1), (1,2), (2,3), (2,4)]

def g1857 : Edges 15 := [(1,0), (1,2), (2,3), (3,4), (3,5), (3,6), (7,8), (7,9), (11,0), (11,12), (13,12), (14,12)]

def g1858 : Edges 11 := [(1,0), (1,2), (2,3), (3,4), (3,5), (3,6), (7,0), (7,8), (9,8), (10,8)]

noncomputable def middle255grade : Fin 11 → ℕ := ([0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]).get

def g1859 : Edges 10 := [(1,0), (1,2), (2,3), (3,4), (3,5), (3,6), (8,7), (9,7)]

def g1860 : Edges 7 := [(1,0), (1,2), (2,3), (3,4), (3,5), (3,6)]

def g1861 : Edges 10 := [(1,0), (1,2), (2,3), (3,4), (3,5), (3,6), (7,0)]

def g1862 : Edges 15 := [(1,0), (1,2), (1,7), (2,3), (3,4), (3,5), (3,6), (10,7), (11,0), (11,12), (13,12), (14,12)]

def g1863 : Edges 13 := [(1,0), (1,2), (1,7), (2,3), (3,4), (3,5), (3,6), (8,7), (9,0), (9,10), (11,10), (12,10)]

noncomputable def middle256grade : Fin 13 → ℕ := ([0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g1864 : Edges 12 := [(1,2), (2,3), (2,4), (2,5), (7,6), (8,0), (8,9), (10,9), (11,9)]

def g1865 : Edges 12 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (7,6), (8,9), (10,9), (11,9)]

def g1866 : Edges 15 := [(1,0), (1,2), (1,7), (2,3), (3,4), (3,5), (3,6), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (14,12)]

noncomputable def middle257grade : Fin 15 → ℕ := ([0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g1867 : Edges 14 := [(1,2), (2,3), (2,4), (2,5), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11), (13,11)]

def g1868 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (6,5), (6,7), (8,5)]

def g1869 : Edges 14 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (7,6), (7,8), (9,6), (10,11), (12,11), (13,11)]

def g1870 : Edges 10 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (7,6), (7,8), (9,6)]

def g1871 : Edges 9 := [(0,1), (1,2), (2,3), (2,4), (2,5), (6,7)]

def g1872 : Edges 15 := [(1,0), (1,2), (1,7), (2,3), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (11,0), (11,12), (13,12), (14,12)]

noncomputable def middle258grade : Fin 15 → ℕ := ([0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g1873 : Edges 14 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (10,11), (12,11), (13,11)]

def g1874 : Edges 10 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9)]

def g1875 : Edges 9 := [(0,1), (1,2), (2,3), (2,4), (2,5), (6,7), (6,8)]

def g1876 : Edges 14 := [(1,2), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (10,0), (10,11), (12,11), (13,11)]

def g1877 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8)]

def g1878 : Edges 15 := [(1,0), (1,2), (1,7), (2,3), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (11,7), (13,12), (14,12)]

def g1879 : Edges 12 := [(1,0), (1,2), (1,7), (2,3), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (11,7)]

noncomputable def middle259grade : Fin 12 → ℕ := ([0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g1880 : Edges 11 := [(1,0), (1,2), (2,3), (3,4), (3,5), (3,6), (7,8), (7,9)]

def g1881 : Edges 11 := [(1,2), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (10,6)]

def g1882 : Edges 6 := [(1,2), (2,3), (2,4), (2,5)]

def g1883 : Edges 15 := [(1,0), (1,2), (1,7), (2,3), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (11,7), (12,0)]

def g1884 : Edges 13 := [(1,0), (1,2), (1,7), (2,3), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (11,7), (12,0)]

noncomputable def middle260grade : Fin 13 → ℕ := ([0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g1885 : Edges 12 := [(1,2), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (10,6), (11,0)]

def g1886 : Edges 7 := [(1,2), (2,3), (2,4), (2,5), (6,0)]

def g1887 : Edges 12 := [(1,0), (1,2), (2,3), (3,4), (3,5), (3,6), (7,8), (7,9), (11,0)]

def g1888 : Edges 8 := [(1,0), (1,2), (2,3), (3,4), (3,5), (3,6), (7,0)]

def g1889 : Edges 15 := [(1,0), (1,2), (1,7), (2,3), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (11,7), (12,0), (12,13), (14,13)]

noncomputable def middle261grade : Fin 15 → ℕ := ([0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g1890 : Edges 14 := [(1,2), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (10,6), (11,0), (11,12), (13,12)]

def g1891 : Edges 9 := [(1,2), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7)]

def g1892 : Edges 14 := [(1,0), (1,2), (2,3), (3,4), (3,5), (3,6), (7,8), (7,9), (11,0), (11,12), (13,12)]

def g1893 : Edges 10 := [(1,0), (1,2), (2,3), (3,4), (3,5), (3,6), (7,0), (7,8), (9,8)]

def g1894 : Edges 9 := [(0,1), (1,2), (2,3), (2,4), (2,5), (6,7), (8,7)]

def g1895 : Edges 5 := [(1,0), (2,0), (2,3), (4,3)]

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
