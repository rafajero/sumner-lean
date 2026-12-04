import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer04x01
import Sumner_ShortGapsLayer06x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g2 g3 g1) (PortOrder.four_bounds g1 g2 g3 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg3) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g3 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 12 :=
  combine_pieces g14 g15 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @boundg15) (by exact @boundg5) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 13 :=
  combine_pieces g21 g22 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg22) (by exact @boundg5) (by decide) (by decide)

theorem fixed013956359v1n1 : Universal (edge g26) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g26))).get ([a3] : List (PortOrder.Rule (edge g26))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed013956359v11n1 : Universal (edge g33) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g33))).get ([a4] : List (PortOrder.Rule (edge g33))).get 32 16 (by decide) (by decide) (by decide)

noncomputable def a5 : PortOrder.Rule (edge g40) :=
  PortOrder.labelled g40 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g41 g23 g1) (PortOrder.four_bounds g1 g41 g23 g1 (by exact @boundg1) (by exact @boundg41) (by exact @boundg23) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g40.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g41 g23 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 15 :=
  combine_pieces g51 g52 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    14 6 (by exact @boundg52) (by exact @boundg43) (by decide) (by decide)

noncomputable def a7 : PortOrder.Rule (edge g55) :=
  PortOrder.labelled g55 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g56 g23 g1) (PortOrder.four_bounds g1 g56 g23 g1 (by exact @boundg1) (by exact @boundg56) (by exact @boundg23) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g55.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g56 g23 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 14 :=
  by_window ([g63p3, g63p1] : List (Rule (edge g63))).get 14 0 7 (by decide) (by decide)

noncomputable def a9 : PortOrder.Rule (edge g67) :=
  PortOrder.labelled g67 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g68 g23 g1) (PortOrder.four_bounds g1 g68 g23 g1 (by exact @boundg1) (by exact @boundg68) (by exact @boundg23) (by exact @boundg1))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g67.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g68 g23 g1) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a10 : PortOrder.Rule (edge g70) :=
  PortOrder.labelled g70 (PortOrder.four 0 14 2 0) (PortOrder.four 0 16 2 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g71 g23 g1) (PortOrder.four_bounds g1 g71 g23 g1 (by exact @boundg1) (by exact @boundg71) (by exact @boundg23) (by exact @boundg1))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g70.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g71 g23 g1) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg79 : Universal (edge g79) 15 :=
  combine_pieces g79 g52 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    14 6 (by exact @boundg52) (by exact @boundg69) (by decide) (by decide)

noncomputable def a12 : PortOrder.Rule (edge g80) :=
  PortOrder.labelled g80 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g81 g23 g1) (PortOrder.four_bounds g1 g81 g23 g1 (by exact @boundg1) (by exact @boundg81) (by exact @boundg23) (by exact @boundg1))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g80.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g81 g23 g1) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g86p4 : Rule (edge g86) :=
  labelled_rule g86 g1 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg1) (by exact @boundg92) (by decide) (by decide)

def g97p3 : Rule (edge g97) :=
  labelled_rule g97 g1 g98 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 29 (by exact @boundg1) (by exact @boundg98) (by decide) (by decide)

def g111p4 : Rule (edge g111) :=
  labelled_rule g111 g1 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg1) (by exact @boundg112) (by decide) (by decide)

theorem fixed117865175v3n1 : Universal (edge g117) 32 :=
  ScoreSeed.by_scores ([g117p0, g117p1] : List (Rule (edge g117))).get 32 14 18 (by decide) middle10

theorem boundg124 : Universal (edge g124) 19 :=
  combine_pieces g124 g125 g106 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 7, .inl 8]).get
    14 10 (by exact @boundg125) (by exact @boundg106) (by decide) (by decide)

theorem fixed124415525v1n2 : Universal (edge g134) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g134))).get ([a22] : List (PortOrder.Rule (edge g134))).get 34 17 (by decide) (by decide) (by decide)

def g140p2 : Rule (edge g140) :=
  labelled_rule g140 g1 g143 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg1) (by exact @boundg143) (by decide) (by decide)

theorem fixed124415537v1n2 : Universal (edge g149) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g149))).get ([a25] : List (PortOrder.Rule (edge g149))).get 34 17 (by decide) (by decide) (by decide)

theorem boundg158 : Universal (edge g158) 13 :=
  ScoreSeed.by_scores ([g158p0, g158p3, g158p2] : List (Rule (edge g158))).get 13 5 6 (by decide) middle13

theorem gap124415561v2n1 : Universal (LeafTransfer.Add (edge PortBatch.entry124415561.tree) 2 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry124415561.tree 2 true g163 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed124415561v2n1) (by decide)

theorem boundg173 : Universal (edge g173) 12 :=
  combine_pieces g173 g15 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7]).get
    12 4 (by exact @boundg15) (by exact @boundg9) (by decide) (by decide)

theorem boundg181 : Universal (edge g181) 13 :=
  combine_pieces g181 g89 g182 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7]).get
    8 8 (by exact @boundg89) (by exact @boundg182) (by decide) (by decide)

theorem boundg185 : Universal (edge g185) 13 :=
  combine_pieces g185 g22 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8]).get
    12 4 (by exact @boundg22) (by exact @boundg9) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
