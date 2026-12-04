import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer04x01
import Sumner_ShortGapsLayer05x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg441 : Universal (edge g441) 11 :=
  combine_pieces g441 g442 g23 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inl 5, .inl 6]).get
    11 2 (by exact @boundg442) (by exact @boundg23) (by decide) (by decide)

noncomputable def a68 : PortOrder.Rule (edge g443) :=
  PortOrder.labelled g443 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g444 g23 g1) (PortOrder.four_bounds g1 g444 g23 g1 (by exact @boundg1) (by exact @boundg444) (by exact @boundg23) (by exact @boundg1))
    a68roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g443.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g444 g23 g1) p)) (a68roles e.1) (a68roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg446 : Universal (edge g446) 16 :=
  combine_pieces g446 g447 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    16 6 (by exact @boundg447) (by exact @boundg69) (by decide) (by decide)

theorem gap215330815v2n1 : Universal (LeafTransfer.Add (edge PortBatch.entry215330815.tree) 2 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry215330815.tree 2 true g453 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215330815v2n1) (by decide)

theorem gap215330815v2n2 : Universal (LeafTransfer.Add (edge PortBatch.entry215330815.tree) 2 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry215330815.tree 2 true g455 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215330815v2n2) (by decide)

theorem boundg458 : Universal (edge g458) 15 :=
  combine_pieces g458 g435 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    14 6 (by exact @boundg435) (by exact @boundg69) (by decide) (by decide)

theorem boundg463 : Universal (edge g463) 14 :=
  LeafCertificates.relabel g463 g435 ([2, 3, 4, 5, 6, 1, 0, 7, 8]).get true (by decide) (by decide) (by exact @boundg435) (by decide)

theorem boundg485 : Universal (edge g485) 14 :=
  combine_pieces g485 g486 g29 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @boundg486) (by exact @boundg29) (by decide) (by decide)

theorem boundg492 : Universal (edge g492) 11 :=
  combine_pieces g492 g442 g102 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 2 (by exact @boundg442) (by exact @boundg102) (by decide) (by decide)

theorem boundg501 : Universal (edge g501) 14 :=
  by_window ([g501p4, g501p2] : List (Rule (edge g501))).get 14 0 7 (by decide) (by decide)

theorem boundg507 : Universal (edge g507) 12 :=
  LeafCertificates.relabel g507 g64 ([1, 6, 0, 2, 3, 4, 5, 7, 8]).get false (by decide) (by decide) (by exact @boundg64) (by decide)

noncomputable def a86 : PortOrder.Rule (edge g508) :=
  PortOrder.labelled g508 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g23 g509 g1) (PortOrder.four_bounds g1 g23 g509 g1 (by exact @boundg1) (by exact @boundg23) (by exact @boundg509) (by exact @boundg1))
    a86roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g508.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g23 g509 g1) p)) (a86roles e.1) (a86roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg520 : Universal (edge g520) 15 :=
  combine_pieces g520 g521 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    15 6 (by exact @boundg521) (by exact @boundg43) (by decide) (by decide)

theorem boundg526 : Universal (edge g526) 15 :=
  combine_pieces g526 g527 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    14 6 (by exact @boundg527) (by exact @boundg43) (by decide) (by decide)

theorem boundg532 : Universal (edge g532) 16 :=
  combine_pieces g532 g533 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    15 6 (by exact @boundg533) (by exact @boundg43) (by decide) (by decide)

theorem boundg539 : Universal (edge g539) 14 :=
  LeafCertificates.relabel g539 g486 ([3, 2, 1, 0, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg486) (by decide)

noncomputable def a93 : PortOrder.Rule (edge g543) :=
  PortOrder.labelled g543 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g23 g544 g1) (PortOrder.four_bounds g1 g23 g544 g1 (by exact @boundg1) (by exact @boundg23) (by exact @boundg544) (by exact @boundg1))
    a93roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g543.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g23 g544 g1) p)) (a93roles e.1) (a93roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg546 : Universal (edge g546) 15 :=
  combine_pieces g546 g521 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    15 6 (by exact @boundg521) (by exact @boundg69) (by decide) (by decide)

theorem boundg548 : Universal (edge g548) 15 :=
  combine_pieces g548 g527 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    14 6 (by exact @boundg527) (by exact @boundg69) (by decide) (by decide)

theorem boundg550 : Universal (edge g550) 16 :=
  combine_pieces g550 g533 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    15 6 (by exact @boundg533) (by exact @boundg69) (by decide) (by decide)

theorem boundg556 : Universal (edge g556) 14 :=
  combine_pieces g556 g4 g45 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 6 (by exact @boundg4) (by exact @boundg45) (by decide) (by decide)

theorem boundg558 : Universal (edge g558) 20 :=
  combine_pieces g558 g559 g560 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9]).get
    16 10 (by exact @boundg559) (by exact @boundg560) (by decide) (by decide)

theorem boundg567 : Universal (edge g567) 11 :=
  combine_pieces g567 g442 g49 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6]).get
    11 3 (by exact @boundg442) (by exact @boundg49) (by decide) (by decide)

theorem boundg573 : Universal (edge g573) 14 :=
  combine_pieces g573 g574 g398 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 6 (by exact @boundg574) (by exact @boundg398) (by decide) (by decide)

theorem boundg582 : Universal (edge g582) 16 :=
  LeafCertificates.relabel g582 g559 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg559) (by decide)

theorem boundg590 : Universal (edge g590) 12 :=
  by_window ([g590p2, g590p1] : List (Rule (edge g590))).get 12 6 0 (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
