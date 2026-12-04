import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer04x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg4 : Universal (edge g4) 13 :=
  ScoreSeed.by_scores ([g4p2, g4p3] : List (Rule (edge g4))).get 13 6 6 (by decide) middle0

def g15p1 : Rule (edge g15) :=
  labelled_rule g15 g1 g17 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg1) (by exact @boundg17) (by decide) (by decide)

def g22p1 : Rule (edge g22) :=
  labelled_rule g22 g1 g24 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg24) (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 13 :=
  combine_pieces g27 g28 g29 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 4 (by exact @boundg28) (by exact @boundg29) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 12 :=
  combine_pieces g34 g35 g29 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @boundg35) (by exact @boundg29) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 15 :=
  ScoreSeed.by_scores ([g42p2, g42p3] : List (Rule (edge g42))).get 15 7 7 (by decide) middle2

def g52p2 : Rule (edge g52) :=
  labelled_rule g52 g53 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg53) (by exact @boundg1) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 14 :=
  by_window ([g57p3, g57p1] : List (Rule (edge g57))).get 14 0 7 (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 12 :=
  combine_pieces g64 g65 g6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 1 (by exact @boundg65) (by exact @boundg6) (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 16 :=
  ScoreSeed.by_scores ([g72p2, g72p3] : List (Rule (edge g72))).get 16 7 8 (by decide) middle4

theorem boundg93 : Universal (edge g93) 16 :=
  ScoreSeed.by_scores ([g93p0, g93p4] : List (Rule (edge g93))).get 16 7 8 (by decide) middle6

theorem boundg99 : Universal (edge g99) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge g99))).get ([a15, a16] : List (PortOrder.Rule (edge g99))).get 29 14 (by decide) (by decide) (by decide)

theorem boundg104 : Universal (edge g104) 18 :=
  combine_pieces g104 g105 g106 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 7]).get
    13 10 (by exact @boundg105) (by exact @boundg106) (by decide) (by decide)

theorem boundg113 : Universal (edge g113) 14 :=
  ScoreSeed.by_scores ([g113p0, g113p4] : List (Rule (edge g113))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge g113) (E:=edge g114) (by decide) middle9 (by decide))

theorem boundg118 : Universal (edge g118) 18 :=
  combine_pieces g118 g119 g106 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 7]).get
    12 10 (by exact @boundg119) (by exact @boundg106) (by decide) (by decide)

def g125p0 : Rule (edge g125) :=
  labelled_rule g125 g1 g65 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 12 (by exact @boundg1) (by exact @boundg65) (by decide) (by decide)

theorem boundg126 : Universal (edge g126) 21 :=
  combine_pieces g126 g122 g65 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 6, .inr 7]).get
    16 12 (by exact @boundg122) (by exact @boundg65) (by decide) (by decide)

theorem fixed124415525v1n1 : Universal (edge g127) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g127))).get ([a20] : List (PortOrder.Rule (edge g127))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg135 : Universal (edge g135) 15 :=
  combine_pieces g135 g136 g131 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6]).get
    11 8 (by exact @boundg136) (by exact @boundg131) (by decide) (by decide)

theorem boundg144 : Universal (edge g144) 12 :=
  LeafCertificates.relabel g144 g35 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg35) (by decide)

theorem fixed124415537v1n1 : Universal (edge g146) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g146))).get ([a24] : List (PortOrder.Rule (edge g146))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg150 : Universal (edge g150) 14 :=
  combine_pieces g150 g136 g148 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6]).get
    11 7 (by exact @boundg136) (by exact @boundg148) (by decide) (by decide)

noncomputable def a27 : PortOrder.Rule (edge g163) :=
  PortOrder.labelled g163 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g1 g128 g164 g1) (PortOrder.four_bounds g1 g128 g164 g1 (by exact @boundg1) (by exact @boundg128) (by exact @boundg164) (by exact @boundg1))
    a27roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g163.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g128 g164 g1) p)) (a27roles e.1) (a27roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed124415561v2n2 : Universal (edge g167) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g167))).get ([a28] : List (PortOrder.Rule (edge g167))).get 34 17 (by decide) (by decide) (by decide)

def g172p0 : Rule (edge g172) :=
  labelled_rule g172 g174 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg174) (by exact @boundg1) (by decide) (by decide)

theorem boundg183 : Universal (edge g183) 8 :=
  by_window ([g183p0, g183p2] : List (Rule (edge g183))).get 8 0 4 (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
