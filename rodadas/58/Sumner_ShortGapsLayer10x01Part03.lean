import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer04x01
import Sumner_ShortGapsLayer05x01
import Sumner_ShortGapsLayer07x01
import Sumner_ShortGapsLayer09x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg623 : Universal (edge g623) 14 :=
  LeafCertificates.relabel g623 g542 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg542) (by decide)

theorem fixed314128340v0n1 : Universal (edge g624) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g624))).get ([a117] : List (PortOrder.Rule (edge g624))).get 32 16 (by decide) (by decide) (by decide)

theorem gap314128340v1n1 : Universal (LeafTransfer.Add (edge PortBatch.entry314128340.tree) 1 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry314128340.tree 1 true g627 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314128340v1n1) (by decide)

theorem gap314128340v1n2 : Universal (LeafTransfer.Add (edge PortBatch.entry314128340.tree) 1 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry314128340.tree 1 true g630 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314128340v1n2) (by decide)

theorem boundg634 : Universal (edge g634) 18 :=
  combine_pieces g634 g635 g636 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10]).get
    18 6 (by exact @boundg635) (by exact @boundg636) (by decide) (by decide)

theorem boundg651 : Universal (edge g651) 14 :=
  combine_pieces g651 g469 g6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg469) (by exact @boundg6) (by decide) (by decide)

theorem gap314128340v11n1 : Universal (LeafTransfer.Add (edge PortBatch.entry314128340.tree) 11 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry314128340.tree 11 false g652 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314128340v11n1) (by decide)

noncomputable def a123 : PortOrder.Rule (edge g655) :=
  PortOrder.labelled g655 (PortOrder.four 0 13 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 16 0)
    (PortOrder.forests g1 g656 g49 g1) (PortOrder.four_bounds g1 g656 g49 g1 (by exact @boundg1) (by exact @boundg656) (by exact @boundg49) (by exact @boundg1))
    a123roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g655.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g656 g49 g1) p)) (a123roles e.1) (a123roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem gap314131412v1n2 : Universal (LeafTransfer.Add (edge PortBatch.entry314131412.tree) 1 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry314131412.tree 1 true g661 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314131412v1n2) (by decide)

theorem boundg665 : Universal (edge g665) 20 :=
  combine_pieces g665 g666 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inl 10, .inl 11]).get
    20 6 (by exact @boundg666) (by exact @boundg45) (by decide) (by decide)

theorem boundg676 : Universal (edge g676) 21 :=
  combine_pieces g676 g331 g469 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    12 14 (by exact @boundg331) (by exact @boundg469) (by decide) (by decide)

noncomputable def a130 : PortOrder.Rule (edge g683) :=
  PortOrder.labelled g683 (PortOrder.four 0 12 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 15 0)
    (PortOrder.forests g1 g684 g49 g1) (PortOrder.four_bounds g1 g684 g49 g1 (by exact @boundg1) (by exact @boundg684) (by exact @boundg49) (by exact @boundg1))
    a130roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g683.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g684 g49 g1) p)) (a130roles e.1) (a130roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed318015378v0n2 : Universal (edge g691) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g691))).get ([a133] : List (PortOrder.Rule (edge g691))).get 34 17 (by decide) (by decide) (by decide)

theorem fixed318015378v2n1 : Universal (edge g693) 32 :=
  PortOrder.by_crossing ([g693p0] : List (Rule (edge g693))).get ([a134] : List (PortOrder.Rule (edge g693))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed320113264v12n1 : Universal (edge g703) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g703))).get ([a135] : List (PortOrder.Rule (edge g703))).get 32 16 (by decide) (by decide) (by decide)

theorem gap320113268v12n1 : Universal (LeafTransfer.Add (edge PortBatch.entry320113268.tree) 12 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry320113268.tree 12 false g707 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed320113268v12n1) (by decide)

noncomputable def a138 : PortOrder.Rule (edge g709) :=
  PortOrder.labelled g709 (PortOrder.four 0 14 2 0) (PortOrder.four 0 16 2 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g710 g23 g1) (PortOrder.four_bounds g1 g710 g23 g1 (by exact @boundg1) (by exact @boundg710) (by exact @boundg23) (by exact @boundg1))
    a138roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g709.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g710 g23 g1) p)) (a138roles e.1) (a138roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed320113304v12n1 : Universal (edge g711) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g711))).get ([a139] : List (PortOrder.Rule (edge g711))).get 32 16 (by decide) (by decide) (by decide)

theorem gap320113308v12n1 : Universal (LeafTransfer.Add (edge PortBatch.entry320113308.tree) 12 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry320113308.tree 12 false g715 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed320113308v12n1) (by decide)

noncomputable def a142 : PortOrder.Rule (edge g717) :=
  PortOrder.labelled g717 (PortOrder.four 0 14 2 0) (PortOrder.four 0 16 2 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g718 g23 g1) (PortOrder.four_bounds g1 g718 g23 g1 (by exact @boundg1) (by exact @boundg718) (by exact @boundg23) (by exact @boundg1))
    a142roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g717.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g718 g23 g1) p)) (a142roles e.1) (a142roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a143 : PortOrder.Rule (edge g728) :=
  PortOrder.labelled g728 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g729 g317 g1) (PortOrder.four_bounds g1 g729 g317 g1 (by exact @boundg1) (by exact @boundg729) (by exact @boundg317) (by exact @boundg1))
    a143roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g728.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g729 g317 g1) p)) (a143roles e.1) (a143roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed326495956v5n1 : Universal (edge g732) 32 :=
  PortOrder.by_crossing ([g732p1] : List (Rule (edge g732))).get ([a145] : List (PortOrder.Rule (edge g732))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed326495960v5n1 : Universal (edge g737) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g737))).get ([a146] : List (PortOrder.Rule (edge g737))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg739 : Universal (edge g739) 16 :=
  LeafCertificates.relabel g739 g710 ([0, 5, 6, 7, 8, 9, 10, 11, 2, 1, 3, 4, 12, 13]).get false (by decide) (by decide) (by exact @boundg710) (by decide)

theorem boundg743 : Universal (edge g743) 14 :=
  LeafCertificates.relabel g743 g684 ([5, 6, 7, 8, 9, 0, 1, 10, 2, 3, 4, 11]).get false (by decide) (by decide) (by exact @boundg684) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
