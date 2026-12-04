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

theorem boundg3 : Universal (edge g3) 13 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 4 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 12 :=
  by_window ([g15p2, g15p1] : List (Rule (edge g15))).get 12 0 6 (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 12 :=
  by_window ([g22p2, g22p1] : List (Rule (edge g22))).get 12 0 6 (by decide) (by decide)

noncomputable def a3 : PortOrder.Rule (edge g26) :=
  PortOrder.labelled g26 (PortOrder.four 0 11 4 0) (PortOrder.four 0 13 4 0) (PortOrder.four 0 13 15 0)
    (PortOrder.forests g1 g27 g2 g1) (PortOrder.four_bounds g1 g27 g2 g1 (by exact @boundg1) (by exact @boundg27) (by exact @boundg2) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g26.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g27 g2 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a4 : PortOrder.Rule (edge g33) :=
  PortOrder.labelled g33 (PortOrder.four 0 11 4 0) (PortOrder.four 0 12 4 0) (PortOrder.four 0 12 15 0)
    (PortOrder.forests g1 g34 g2 g1) (PortOrder.four_bounds g1 g34 g2 g1 (by exact @boundg1) (by exact @boundg34) (by exact @boundg2) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g33.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g34 g2 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 15 :=
  combine_pieces g41 g42 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    15 6 (by exact @boundg42) (by exact @boundg43) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 14 :=
  ScoreSeed.by_scores ([g52p2, g52p3] : List (Rule (edge g52))).get 14 6 7 (by decide) middle3

theorem boundg56 : Universal (edge g56) 15 :=
  combine_pieces g56 g57 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    14 6 (by exact @boundg57) (by exact @boundg43) (by decide) (by decide)

def g63p1 : Rule (edge g63) :=
  labelled_rule g63 g1 g64 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg1) (by exact @boundg64) (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 15 :=
  combine_pieces g68 g42 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    15 6 (by exact @boundg42) (by exact @boundg69) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 16 :=
  combine_pieces g71 g72 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    16 6 (by exact @boundg72) (by exact @boundg69) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 15 :=
  combine_pieces g81 g57 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    14 6 (by exact @boundg57) (by exact @boundg69) (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 16 :=
  combine_pieces g92 g93 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @boundg93) (by exact @boundg9) (by decide) (by decide)

theorem boundg98 : Universal (edge g98) 29 :=
  combine_pieces g98 g99 g6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    29 1 (by exact @boundg99) (by exact @boundg6) (by decide) (by decide)

def g103p0 : Rule (edge g103) :=
  labelled_rule g103 g104 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg104) (by exact @boundg1) (by decide) (by decide)

theorem boundg112 : Universal (edge g112) 14 :=
  combine_pieces g112 g113 g29 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @boundg113) (by exact @boundg29) (by decide) (by decide)

def g117p0 : Rule (edge g117) :=
  labelled_rule g117 g118 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg118) (by exact @boundg1) (by decide) (by decide)

theorem boundg125 : Universal (edge g125) 14 :=
  by_window ([g125p2, g125p0] : List (Rule (edge g125))).get 14 0 6 (by decide) (by decide)

def g123p1 : Rule (edge g123) :=
  labelled_rule g123 g1 g126 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @boundg1) (by exact @boundg126) (by decide) (by decide)

theorem gap124415525v1n1 : Universal (LeafTransfer.Add (edge PortBatch.entry124415525.tree) 1 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry124415525.tree 1 false g127 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed124415525v1n1) (by decide)

noncomputable def a22 : PortOrder.Rule (edge g134) :=
  PortOrder.labelled g134 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests g1 g128 g135 g1) (PortOrder.four_bounds g1 g128 g135 g1 (by exact @boundg1) (by exact @boundg128) (by exact @boundg135) (by exact @boundg1))
    a22roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g134.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g128 g135 g1) p)) (a22roles e.1) (a22roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg143 : Universal (edge g143) 12 :=
  combine_pieces g143 g144 g29 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @boundg144) (by exact @boundg29) (by decide) (by decide)

theorem gap124415537v1n1 : Universal (LeafTransfer.Add (edge PortBatch.entry124415537.tree) 1 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry124415537.tree 1 false g146 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed124415537v1n1) (by decide)

noncomputable def a25 : PortOrder.Rule (edge g149) :=
  PortOrder.labelled g149 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g128 g150 g1) (PortOrder.four_bounds g1 g128 g150 g1 (by exact @boundg1) (by exact @boundg128) (by exact @boundg150) (by exact @boundg1))
    a25roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g149.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g128 g150 g1) p)) (a25roles e.1) (a25roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g158p2 : Rule (edge g158) :=
  labelled_rule g158 g1 g144 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 12 (by exact @boundg1) (by exact @boundg144) (by decide) (by decide)

theorem fixed124415561v2n1 : Universal (edge g163) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g163))).get ([a27] : List (PortOrder.Rule (edge g163))).get 32 16 (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
