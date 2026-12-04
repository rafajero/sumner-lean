import Sumner_LeafCertificates
import Sumner_PureSites03
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x03
import Sumner_PureSitesLayer01x06
import Sumner_PureSitesLayer01x10
import Sumner_PureSitesLayer01x13
import Sumner_PureSitesLayer01x16
import Sumner_PureSitesLayer01x17
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer02x05

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg2563 : Universal (edge g2563) 16 :=
  LeafCertificates.relabel g2563 g2143 ([3, 2, 1, 0, 4, 5, 6, 7, 13, 12, 14, 9, 8, 10, 11]).get false (by decide) (by decide) (by exact @boundg2143) (by decide)

def g2572p0 : Rule (edge g2572) :=
  labelled_rule g2572 g3 g2573 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg2573) (by decide) (by decide)

theorem boundg2585 : Universal (edge g2585) 14 :=
  LeafCertificates.relabel g2585 g2117 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2117) (by decide)

theorem boundg2595 : Universal (edge g2595) 5 :=
  LeafCertificates.relabel g2595 g1741 ([3, 4, 2, 0, 1]).get false (by decide) (by decide) (by exact @boundg1741) (by decide)

noncomputable def a139 : PortOrder.Rule (edge g2591) :=
  PortOrder.labelled g2591 (PortOrder.four 0 8 0 2) (PortOrder.four 0 8 0 2) (PortOrder.four 0 8 0 10)
    (PortOrder.forests g3 g2596 g3 g45) (PortOrder.four_bounds g3 g2596 g3 g45 (by exact @boundg3) (by exact @boundg2596) (by exact @boundg3) (by exact @boundg45))
    a139roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2591.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2596 g3 g45) p)) (a139roles e.1) (a139roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site326495960v0 : LeafCertificates.Entry :=
  ⟨"c16-326495960",PortBatch.entry326495960.tree,0,false,0,LeafCertificates.tail PortBatch.entry326495960.tree 0 false g2602 16 0
    (by exact @PortBatch.case326495960) (by exact @boundg2602) (by decide) {0,1,9,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2612 : Universal (edge g2612) 7 :=
  LeafCertificates.relabel g2612 g616 ([6, 0, 1, 2, 4, 3, 5]).get true (by decide) (by decide) (by exact @boundg616) (by decide)

noncomputable def a141 : PortOrder.Rule (edge g2618) :=
  PortOrder.labelled g2618 (PortOrder.four 2 0 8 0) (PortOrder.four 2 0 8 0) (PortOrder.four 10 0 8 0)
    (PortOrder.forests g38 g3 g2620 g3) (PortOrder.four_bounds g38 g3 g2620 g3 (by exact @boundg38) (by exact @boundg3) (by exact @boundg2620) (by exact @boundg3))
    a141roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2618.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g38 g3 g2620 g3) p)) (a141roles e.1) (a141roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site329254634v1 : LeafCertificates.Entry :=
  ⟨"c16-329254634",PortBatch.entry329254634.tree,1,true,0,LeafCertificates.tail PortBatch.entry329254634.tree 1 true g2634 16 0
    (by exact @PortBatch.case329254634) (by exact @boundg2634) (by decide) {1,0,2,7,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254634v2 : LeafCertificates.Entry :=
  ⟨"c16-329254634",PortBatch.entry329254634.tree,2,false,0,LeafCertificates.tail PortBatch.entry329254634.tree 2 false g2635 17 0
    (by exact @PortBatch.case329254634) (by exact @boundg2635) (by decide) {2,1,3,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2641 : Universal (edge g2641) 15 :=
  combine_pieces g2641 g2642 g87 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    12 8 (by exact @boundg2642) (by exact @boundg87) (by decide) (by decide)

theorem boundg2643 : Universal (edge g2643) 17 :=
  combine_pieces g2643 g2644 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 3 (by exact @boundg2644) (by exact @boundg26) (by decide) (by decide)

theorem boundg2646 : Universal (edge g2646) 15 :=
  combine_pieces g2646 g2647 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 4 (by exact @boundg2647) (by exact @boundg6) (by decide) (by decide)

theorem boundg2653 : Universal (edge g2653) 10 :=
  combine_pieces g2653 g216 g2654 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 5 (by exact @boundg216) (by exact @boundg2654) (by decide) (by decide)

def g2651p2 : Rule (edge g2651) :=
  labelled_rule g2651 g3 g2655 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg2655) (by decide) (by decide)

theorem boundg2657 : Universal (edge g2657) 15 :=
  combine_pieces g2657 g2658 g2659 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg2658) (by exact @boundg2659) (by decide) (by decide)

theorem boundg2662 : Universal (edge g2662) 9 :=
  combine_pieces g2662 g2663 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5]).get
    8 3 (by exact @boundg2663) (by exact @boundg26) (by decide) (by decide)

def g2661p2 : Rule (edge g2661) :=
  labelled_rule g2661 g3 g2665 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg3) (by exact @boundg2665) (by decide) (by decide)

theorem boundg2666 : Universal (edge g2666) 14 :=
  combine_pieces g2666 g2667 g593 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    14 6 (by exact @boundg2667) (by exact @boundg593) (by decide) (by decide)

theorem boundg2669 : Universal (edge g2669) 12 :=
  combine_pieces g2669 g1068 g24 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 2 (by exact @boundg1068) (by exact @boundg24) (by decide) (by decide)

noncomputable def site329254946v0 : LeafCertificates.Entry :=
  ⟨"c16-329254946",PortBatch.entry329254946.tree,0,false,0,LeafCertificates.tail PortBatch.entry329254946.tree 0 false g2670 16 0
    (by exact @PortBatch.case329254946) (by exact @boundg2670) (by decide) {0,1,9,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2671 : Universal (edge g2671) 16 :=
  LeafCertificates.relabel g2671 g2670 ([0, 8, 9, 10, 11, 12, 13, 14, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2670) (by decide)

theorem boundg2675 : Universal (edge g2675) 5 :=
  LeafCertificates.relabel g2675 g2654 ([0, 3, 4, 1, 2]).get false (by decide) (by decide) (by exact @boundg2654) (by decide)

theorem boundg2678 : Universal (edge g2678) 14 :=
  LeafCertificates.relabel g2678 g2667 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2667) (by decide)

theorem boundg2680 : Universal (edge g2680) 12 :=
  combine_pieces g2680 g2681 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    12 2 (by exact @boundg2681) (by exact @boundg24) (by decide) (by decide)

noncomputable def site329254970v3 : LeafCertificates.Entry :=
  ⟨"c16-329254970",PortBatch.entry329254970.tree,3,true,8,LeafCertificates.tail PortBatch.entry329254970.tree 3 true g2685 24 8
    (by exact @PortBatch.case329254970) (by exact @boundg2685) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254970v4 : LeafCertificates.Entry :=
  ⟨"c16-329254970",PortBatch.entry329254970.tree,4,true,8,LeafCertificates.tail PortBatch.entry329254970.tree 4 true g2685 24 8
    (by exact @PortBatch.case329254970) (by exact @boundg2685) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254970v5 : LeafCertificates.Entry :=
  ⟨"c16-329254970",PortBatch.entry329254970.tree,5,true,8,LeafCertificates.tail PortBatch.entry329254970.tree 5 true g2685 24 8
    (by exact @PortBatch.case329254970) (by exact @boundg2685) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254970v6 : LeafCertificates.Entry :=
  ⟨"c16-329254970",PortBatch.entry329254970.tree,6,true,8,LeafCertificates.tail PortBatch.entry329254970.tree 6 true g2685 24 8
    (by exact @PortBatch.case329254970) (by exact @boundg2685) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254970v7 : LeafCertificates.Entry :=
  ⟨"c16-329254970",PortBatch.entry329254970.tree,7,false,8,LeafCertificates.tail PortBatch.entry329254970.tree 7 false g2686 24 8
    (by exact @PortBatch.case329254970) (by exact @boundg2686) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254970v8 : LeafCertificates.Entry :=
  ⟨"c16-329254970",PortBatch.entry329254970.tree,8,false,8,LeafCertificates.tail PortBatch.entry329254970.tree 8 false g2686 24 8
    (by exact @PortBatch.case329254970) (by exact @boundg2686) (by decide) {8,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2687 : Universal (edge g2687) 24 :=
  LeafCertificates.relabel g2687 g2685 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2685) (by decide)

theorem boundg2688 : Universal (edge g2688) 24 :=
  LeafCertificates.relabel g2688 g2686 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2686) (by decide)

noncomputable def site329255004v2 : LeafCertificates.Entry :=
  ⟨"c16-329255004",PortBatch.entry329255004.tree,2,true,0,LeafCertificates.tail PortBatch.entry329255004.tree 2 true g2689 17 0
    (by exact @PortBatch.case329255004) (by exact @boundg2689) (by decide) {2,1,3,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329255004v3 : LeafCertificates.Entry :=
  ⟨"c16-329255004",PortBatch.entry329255004.tree,3,false,9,LeafCertificates.tail PortBatch.entry329255004.tree 3 false g2690 25 9
    (by exact @PortBatch.case329255004) (by exact @boundg2690) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329255004v4 : LeafCertificates.Entry :=
  ⟨"c16-329255004",PortBatch.entry329255004.tree,4,false,9,LeafCertificates.tail PortBatch.entry329255004.tree 4 false g2690 25 9
    (by exact @PortBatch.case329255004) (by exact @boundg2690) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329255004v5 : LeafCertificates.Entry :=
  ⟨"c16-329255004",PortBatch.entry329255004.tree,5,false,9,LeafCertificates.tail PortBatch.entry329255004.tree 5 false g2690 25 9
    (by exact @PortBatch.case329255004) (by exact @boundg2690) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329255004v6 : LeafCertificates.Entry :=
  ⟨"c16-329255004",PortBatch.entry329255004.tree,6,false,9,LeafCertificates.tail PortBatch.entry329255004.tree 6 false g2690 25 9
    (by exact @PortBatch.case329255004) (by exact @boundg2690) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2692 : Universal (edge g2692) 15 :=
  combine_pieces g2692 g2693 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 4 (by exact @boundg2693) (by exact @boundg6) (by decide) (by decide)

theorem boundg2697 : Universal (edge g2697) 12 :=
  LeafCertificates.relabel g2697 g2681 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg2681) (by decide)

def g2695p1 : Rule (edge g2695) :=
  labelled_rule g2695 g3 g2698 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg2698) (by decide) (by decide)

def g2700p0 : Rule (edge g2700) :=
  labelled_rule g2700 g2701 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7]).get
    8 1 (by exact @boundg2701) (by exact @boundg13) (by decide) (by decide)

def g2702p2 : Rule (edge g2702) :=
  labelled_rule g2702 g3 g2703 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg2703) (by decide) (by decide)

theorem boundg2704 : Universal (edge g2704) 8 :=
  LeafCertificates.relabel g2704 g2659 ([5, 0, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @boundg2659) (by decide)

theorem boundg2709 : Universal (edge g2709) 8 :=
  LeafCertificates.relabel g2709 g780 ([2, 3, 1, 0, 5, 4]).get true (by decide) (by decide) (by exact @boundg780) (by decide)

theorem boundg2710 : Universal (edge g2710) 17 :=
  LeafCertificates.relabel g2710 g2689 ([1, 0, 8, 9, 10, 11, 12, 14, 13, 2, 3, 4, 5, 7, 6]).get true (by decide) (by decide) (by exact @boundg2689) (by decide)

theorem boundg2711 : Universal (edge g2711) 25 :=
  LeafCertificates.relabel g2711 g2690 ([1, 0, 8, 9, 10, 11, 12, 14, 13, 2, 3, 4, 5, 7, 6]).get true (by decide) (by decide) (by exact @boundg2690) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
