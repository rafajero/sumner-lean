import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer04x01
import Sumner_ShortGapsLayer05x01
import Sumner_ShortGapsLayer06x01
import Sumner_ShortGapsLayer08x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem gap013945478v1n1 : Universal (LeafTransfer.Add (edge PortBatch.entry013945478.tree) 1 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry013945478.tree 1 false g0 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed013945478v1n1) (by decide)

theorem fixed013945478v11n1 : Universal (edge g13) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g13))).get ([a1] : List (PortOrder.Rule (edge g13))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed013945478v11n2 : Universal (edge g20) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g20))).get ([a2] : List (PortOrder.Rule (edge g20))).get 34 17 (by decide) (by decide) (by decide)

theorem gap016043136v0n1 : Universal (LeafTransfer.Add (edge PortBatch.entry016043136.tree) 0 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry016043136.tree 0 true g40 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed016043136v0n1) (by decide)

theorem fixed016043136v1n1 : Universal (edge g50) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g50))).get ([a6] : List (PortOrder.Rule (edge g50))).get 32 16 (by decide) (by decide) (by decide)

theorem gap016043136v3n1 : Universal (LeafTransfer.Add (edge PortBatch.entry016043136.tree) 3 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry016043136.tree 3 false g55 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed016043136v3n1) (by decide)

noncomputable def a8 : PortOrder.Rule (edge g61) :=
  PortOrder.labelled g61 (PortOrder.four 0 14 2 0) (PortOrder.four 0 16 2 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g62 g23 g1) (PortOrder.four_bounds g1 g62 g23 g1 (by exact @boundg1) (by exact @boundg62) (by exact @boundg23) (by exact @boundg1))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g61.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g62 g23 g1) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem gap016043139v0n1 : Universal (LeafTransfer.Add (edge PortBatch.entry016043139.tree) 0 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry016043139.tree 0 true g67 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed016043139v0n1) (by decide)

theorem gap016043139v0n2 : Universal (LeafTransfer.Add (edge PortBatch.entry016043139.tree) 0 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry016043139.tree 0 true g70 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed016043139v0n2) (by decide)

theorem fixed016043139v1n1 : Universal (edge g78) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g78))).get ([a11] : List (PortOrder.Rule (edge g78))).get 32 16 (by decide) (by decide) (by decide)

theorem gap016043139v3n1 : Universal (LeafTransfer.Add (edge PortBatch.entry016043139.tree) 3 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry016043139.tree 3 false g80 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed016043139v3n1) (by decide)

noncomputable def a13 : PortOrder.Rule (edge g82) :=
  PortOrder.labelled g82 (PortOrder.four 0 14 2 0) (PortOrder.four 0 16 2 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g83 g23 g1) (PortOrder.four_bounds g1 g83 g23 g1 (by exact @boundg1) (by exact @boundg83) (by exact @boundg23) (by exact @boundg1))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g82.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g83 g23 g1) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 27 :=
  combine_pieces g85 g86 g6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    27 1 (by exact @boundg86) (by exact @boundg6) (by decide) (by decide)

theorem gap025938378v1n2 : Universal (LeafTransfer.Add (edge PortBatch.entry025938378.tree) 1 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry025938378.tree 1 false g97 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed025938378v1n2) (by decide)

theorem gap025938378v6n2 : Universal (LeafTransfer.Add (edge PortBatch.entry025938378.tree) 6 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry025938378.tree 6 false g97 (Sum.elim ([0, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed025938378v1n2) (by decide)

theorem gap025938378v11n2 : Universal (LeafTransfer.Add (edge PortBatch.entry025938378.tree) 11 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry025938378.tree 11 false g97 (Sum.elim ([0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 1, 2, 3, 4, 5]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed025938378v1n2) (by decide)

theorem boundg110 : Universal (edge g110) 23 :=
  combine_pieces g110 g111 g49 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    23 3 (by exact @boundg111) (by exact @boundg49) (by decide) (by decide)

theorem fixed117865175v3n2 : Universal (edge g123) 34 :=
  ScoreSeed.by_scores ([g123p0, g123p1] : List (Rule (edge g123))).get 34 15 20 (by decide) middle11

theorem boundg139 : Universal (edge g139) 20 :=
  combine_pieces g139 g140 g69 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 6 (by exact @boundg140) (by exact @boundg69) (by decide) (by decide)

def g153p3 : Rule (edge g153) :=
  labelled_rule g153 g1 g157 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg1) (by exact @boundg157) (by decide) (by decide)

theorem boundg172 : Universal (edge g172) 22 :=
  ScoreSeed.by_scores ([g172p7, g172p0] : List (Rule (edge g172))).get 22 9 11 (by decide) middle14

theorem boundg180 : Universal (edge g180) 23 :=
  ScoreSeed.by_scores ([g180p0, g180p7, g180p2] : List (Rule (edge g180))).get 23 10 11 (by decide) middle15

theorem boundg227 : Universal (edge g227) 13 :=
  combine_pieces g227 g228 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    13 4 (by exact @boundg228) (by exact @boundg9) (by decide) (by decide)

theorem boundg237 : Universal (edge g237) 14 :=
  combine_pieces g237 g238 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    14 4 (by exact @boundg238) (by exact @boundg9) (by decide) (by decide)

theorem gap125432633v1n2 : Universal (LeafTransfer.Add (edge PortBatch.entry125432633.tree) 1 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry125432633.tree 1 false g268 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125432633v1n2) (by decide)

theorem boundg271 : Universal (edge g271) 20 :=
  combine_pieces g271 g272 g69 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 6 (by exact @boundg272) (by exact @boundg69) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
