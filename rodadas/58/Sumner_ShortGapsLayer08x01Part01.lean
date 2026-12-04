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

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem fixed013945478v1n1 : Universal (edge g0) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g0))).get ([a0] : List (PortOrder.Rule (edge g0))).get 32 16 (by decide) (by decide) (by decide)

noncomputable def a1 : PortOrder.Rule (edge g13) :=
  PortOrder.labelled g13 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g1 g2 g14 g1) (PortOrder.four_bounds g1 g2 g14 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg14) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g14 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a2 : PortOrder.Rule (edge g20) :=
  PortOrder.labelled g20 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g1 g2 g21 g1) (PortOrder.four_bounds g1 g2 g21 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg21) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g20.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g21 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem gap013956359v1n1 : Universal (LeafTransfer.Add (edge PortBatch.entry013956359.tree) 1 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry013956359.tree 1 true g26 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed013956359v1n1) (by decide)

theorem gap013956359v11n1 : Universal (LeafTransfer.Add (edge PortBatch.entry013956359.tree) 11 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry013956359.tree 11 true g33 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed013956359v11n1) (by decide)

theorem fixed016043136v0n1 : Universal (edge g40) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g40))).get ([a5] : List (PortOrder.Rule (edge g40))).get 32 16 (by decide) (by decide) (by decide)

noncomputable def a6 : PortOrder.Rule (edge g50) :=
  PortOrder.labelled g50 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g51 g23 g1) (PortOrder.four_bounds g1 g51 g23 g1 (by exact @boundg1) (by exact @boundg51) (by exact @boundg23) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g50.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g51 g23 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed016043136v3n1 : Universal (edge g55) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g55))).get ([a7] : List (PortOrder.Rule (edge g55))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 16 :=
  combine_pieces g62 g63 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    14 6 (by exact @boundg63) (by exact @boundg43) (by decide) (by decide)

theorem fixed016043139v0n1 : Universal (edge g67) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g67))).get ([a9] : List (PortOrder.Rule (edge g67))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed016043139v0n2 : Universal (edge g70) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g70))).get ([a10] : List (PortOrder.Rule (edge g70))).get 34 17 (by decide) (by decide) (by decide)

noncomputable def a11 : PortOrder.Rule (edge g78) :=
  PortOrder.labelled g78 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g79 g23 g1) (PortOrder.four_bounds g1 g79 g23 g1 (by exact @boundg1) (by exact @boundg79) (by exact @boundg23) (by exact @boundg1))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g78.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g79 g23 g1) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed016043139v3n1 : Universal (edge g80) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g80))).get ([a12] : List (PortOrder.Rule (edge g80))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 16 :=
  combine_pieces g83 g63 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    14 6 (by exact @boundg63) (by exact @boundg69) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 27 :=
  ScoreSeed.by_scores ([g86p0, g86p4] : List (Rule (edge g86))).get 27 13 15 (by decide) (PortOrder.turn_middle (D:=edge g86) (E:=edge g87) (by decide) middle5 (by decide))

theorem fixed025938378v1n2 : Universal (edge g97) 34 :=
  PortOrder.by_crossing ([g97p3] : List (Rule (edge g97))).get ([a17] : List (PortOrder.Rule (edge g97))).get 34 17 (by decide) (by decide) (by decide)

theorem boundg111 : Universal (edge g111) 23 :=
  PortOrder.by_crossing ([g111p4] : List (Rule (edge g111))).get ([a18, a19] : List (PortOrder.Rule (edge g111))).get 23 11 (by decide) (by decide) (by decide)

theorem gap117865175v3n1 : Universal (LeafTransfer.Add (edge PortBatch.entry117865175.tree) 3 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry117865175.tree 3 false g117 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed117865175v3n1) (by decide)

def g123p0 : Rule (edge g123) :=
  labelled_rule g123 g124 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg124) (by exact @boundg1) (by decide) (by decide)

theorem gap124415525v1n2 : Universal (LeafTransfer.Add (edge PortBatch.entry124415525.tree) 1 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry124415525.tree 1 false g134 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed124415525v1n2) (by decide)

theorem boundg140 : Universal (edge g140) 20 :=
  by_window ([g140p6, g140p2] : List (Rule (edge g140))).get 20 0 10 (by decide) (by decide)

theorem gap124415537v1n2 : Universal (LeafTransfer.Add (edge PortBatch.entry124415537.tree) 1 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry124415537.tree 1 false g149 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed124415537v1n2) (by decide)

theorem boundg157 : Universal (edge g157) 13 :=
  combine_pieces g157 g158 g23 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 2 (by exact @boundg158) (by exact @boundg23) (by decide) (by decide)

def g172p7 : Rule (edge g172) :=
  labelled_rule g172 g1 g173 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg1) (by exact @boundg173) (by decide) (by decide)

def g180p0 : Rule (edge g180) :=
  labelled_rule g180 g181 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @boundg181) (by exact @boundg1) (by decide) (by decide)

def g180p7 : Rule (edge g180) :=
  labelled_rule g180 g1 g185 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg1) (by exact @boundg185) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
