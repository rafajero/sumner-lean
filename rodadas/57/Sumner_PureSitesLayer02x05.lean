import Sumner_LeafCertificates
import Sumner_PureSites03
import Sumner_PureSitesLayer01x16
import Sumner_PureSitesLayer01x17

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem middle299 : PortOrder.Middle (edge g2506) 27 12 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2506) middle299grade 27 12 13 {9}
    [(0,9,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (6,1,false,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (3,2,true,0), (7,6,true,0), (8,6,true,0), (4,3,false,0), (5,3,false,0), (10,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2506) (edge g13) middle299grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2513 : Universal (edge g2513) 17 :=
  LeafCertificates.relabel g2513 PortBatch.g755 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg755) (by decide)

theorem middle300 : PortOrder.Middle (edge g2515) 26 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2515) middle300grade 26 12 15 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (6,1,true,0), (11,0,true,0), (7,6,true,0), (12,11,false,0), (13,12,true,0), (14,13,false,0), (9,6,true,0), (10,6,true,0), (8,7,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2515) (edge g13) middle300grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2520 : Universal (edge g2520) 9 :=
  LeafCertificates.relabel g2520 PortBatch.g759 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg759) (by decide)

def g2523p2 : Rule (edge g2523) :=
  labelled_rule g2523 g26 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 2 (by exact @boundg26) (by exact @boundg38) (by decide) (by decide)

theorem boundg2524 : Universal (edge g2524) 14 :=
  LeafCertificates.relabel g2524 PortBatch.g774 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg774) (by decide)

theorem boundg2527 : Universal (edge g2527) 14 :=
  LeafCertificates.relabel g2527 PortBatch.g761 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg761) (by decide)

theorem boundg2535 : Universal (edge g2535) 7 :=
  LeafCertificates.relabel g2535 PortBatch.g762 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg762) (by decide)

theorem boundg2538 : Universal (edge g2538) 18 :=
  LeafCertificates.relabel g2538 PortBatch.g757 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg757) (by decide)

theorem boundg2541 : Universal (edge g2541) 10 :=
  LeafCertificates.relabel g2541 PortBatch.g769 ([1, 0, 3, 4, 5, 6, 7, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg769) (by decide)

theorem boundg2544 : Universal (edge g2544) 13 :=
  LeafCertificates.relabel g2544 PortBatch.g767 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg767) (by decide)

theorem boundg2546 : Universal (edge g2546) 12 :=
  LeafCertificates.relabel g2546 PortBatch.g773 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg773) (by decide)

theorem boundg2573 : Universal (edge g2573) 11 :=
  LeafCertificates.relabel g2573 g152 ([3, 2, 1, 0, 9, 8, 10, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @boundg152) (by decide)

theorem middle301 : PortOrder.Middle (edge g2587) 27 12 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2587) middle301grade 27 12 13 {2}
    [(1,2,false,0), (0,1,true,0), (4,1,true,0), (8,0,false,0), (11,0,false,0), (5,4,false,0), (6,4,false,0), (9,8,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (10,9,true,0), (7,4,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2587) (edge g13) middle301grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2596 : Universal (edge g2596) 8 :=
  LeafCertificates.relabel g2596 g270 ([7, 0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg270) (by decide)

theorem boundg2602 : Universal (edge g2602) 16 :=
  LeafCertificates.relabel g2602 PortBatch.g792 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg792) (by decide)

theorem middle302 : PortOrder.Middle (edge g2605) 27 12 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2605) middle302grade 27 12 13 {2}
    [(1,2,false,0), (0,1,true,0), (4,1,true,0), (8,0,false,0), (11,0,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (9,8,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (10,9,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2605) (edge g13) middle302grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2620 : Universal (edge g2620) 8 :=
  combine_pieces g2620 g253 g193 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3]).get
    6 4 (by exact @boundg253) (by exact @boundg193) (by decide) (by decide)

theorem boundg2634 : Universal (edge g2634) 16 :=
  LeafCertificates.relabel g2634 PortBatch.g803 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg803) (by decide)

theorem boundg2635 : Universal (edge g2635) 17 :=
  LeafCertificates.relabel g2635 PortBatch.g811 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg811) (by decide)

theorem middle303 : PortOrder.Middle (edge g2637) 26 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2637) middle303grade 26 11 13 {0}
    [(1,0,false,0), (8,0,false,0), (2,1,true,0), (6,1,true,0), (7,1,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (12,8,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (13,0,true,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2637) (edge g13) middle303grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2639 : Universal (edge g2639) 13 :=
  LeafCertificates.relabel g2639 PortBatch.g804 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg804) (by decide)

theorem boundg2642 : Universal (edge g2642) 12 :=
  LeafCertificates.relabel g2642 g95 ([1, 2, 3, 4, 5, 0, 6]).get false (by decide) (by decide) (by exact @boundg95) (by decide)

theorem boundg2644 : Universal (edge g2644) 17 :=
  LeafCertificates.relabel g2644 PortBatch.g812 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg812) (by decide)

theorem middle304 : PortOrder.Middle (edge g2645) 27 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2645) middle304grade 27 11 14 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (0,1,false,0), (7,1,false,0), (8,0,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (12,8,false,0), (13,0,false,0), (14,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2645) (edge g13) middle304grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2647 : Universal (edge g2647) 15 :=
  LeafCertificates.relabel g2647 PortBatch.g815 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg815) (by decide)

theorem middle305 : PortOrder.Middle (edge g2652) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2652) middle305grade 18 8 9 {0}
    [(1,0,false,0), (2,1,true,0), (7,1,true,0), (8,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (9,0,true,0), (10,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2652) (edge g13) middle305grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2654 : Universal (edge g2654) 5 :=
  LeafCertificates.relabel g2654 g61 ([1, 2, 3, 0, 4]).get false (by decide) (by decide) (by exact @boundg61) (by decide)

theorem boundg2655 : Universal (edge g2655) 10 :=
  LeafCertificates.relabel g2655 PortBatch.g813 ([0, 1, 4, 5, 6, 7, 2, 3, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg813) (by decide)

theorem middle306 : PortOrder.Middle (edge g2656) 26 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2656) middle306grade 26 11 13 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (0,1,false,0), (7,1,false,0), (8,1,false,0), (9,0,true,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (13,0,false,0), (14,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2656) (edge g13) middle306grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2658 : Universal (edge g2658) 10 :=
  LeafCertificates.relabel g2658 PortBatch.g807 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg807) (by decide)

theorem boundg2659 : Universal (edge g2659) 8 :=
  LeafCertificates.relabel g2659 PortBatch.g802 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg802) (by decide)

theorem middle307 : PortOrder.Middle (edge g2661) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2661) middle307grade 15 6 7 {0}
    [(1,0,true,0), (4,0,true,0), (2,1,false,0), (3,1,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (8,0,false,0), (9,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2661) (edge g13) middle307grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2663 : Universal (edge g2663) 8 :=
  LeafCertificates.relabel g2663 PortBatch.g810 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg2665 : Universal (edge g2665) 13 :=
  LeafCertificates.relabel g2665 PortBatch.g818 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg818) (by decide)

theorem boundg2667 : Universal (edge g2667) 14 :=
  LeafCertificates.relabel g2667 PortBatch.g827 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg827) (by decide)

theorem boundg2670 : Universal (edge g2670) 16 :=
  LeafCertificates.relabel g2670 PortBatch.g832 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg832) (by decide)

theorem boundg2681 : Universal (edge g2681) 12 :=
  LeafCertificates.relabel g2681 g34 ([1, 2, 3, 4, 5, 6, 0]).get false (by decide) (by decide) (by exact @boundg34) (by decide)

theorem boundg2685 : Universal (edge g2685) 24 :=
  LeafCertificates.relabel g2685 PortBatch.g840 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg840) (by decide)

theorem boundg2686 : Universal (edge g2686) 24 :=
  LeafCertificates.relabel g2686 PortBatch.g882 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg882) (by decide)

theorem boundg2689 : Universal (edge g2689) 17 :=
  LeafCertificates.relabel g2689 PortBatch.g908 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg908) (by decide)

theorem boundg2690 : Universal (edge g2690) 25 :=
  LeafCertificates.relabel g2690 PortBatch.g929 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg929) (by decide)

theorem middle308 : PortOrder.Middle (edge g2691) 26 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2691) middle308grade 26 11 14 {8}
    [(0,8,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (1,0,false,0), (14,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (12,8,true,0), (7,1,false,0), (13,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2691) (edge g13) middle308grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2693 : Universal (edge g2693) 15 :=
  LeafCertificates.relabel g2693 PortBatch.g912 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg912) (by decide)

theorem middle309 : PortOrder.Middle (edge g2695) 26 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2695) middle309grade 26 11 15 {8}
    [(0,8,true,0), (9,8,true,0), (10,8,true,0), (1,0,false,0), (14,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (7,1,true,0), (11,8,true,0), (12,8,true,0), (13,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2695) (edge g13) middle309grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2698 : Universal (edge g2698) 16 :=
  LeafCertificates.relabel g2698 PortBatch.g896 ([0, 8, 9, 10, 11, 12, 13, 1, 2, 3, 4, 5, 7, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg896) (by decide)

theorem boundg2701 : Universal (edge g2701) 8 :=
  LeafCertificates.relabel g2701 PortBatch.g528 ([0, 1, 3, 2, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg528) (by decide)

theorem middle310 : PortOrder.Middle (edge g2702) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2702) middle310grade 14 6 7 {2}
    [(0,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (1,0,false,0), (8,0,false,0), (6,2,true,0), (7,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2702) (edge g13) middle310grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg2703 : Universal (edge g2703) 8 :=
  LeafCertificates.relabel g2703 PortBatch.g534 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg534) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
