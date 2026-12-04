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

theorem gap013945478v11n1 : Universal (LeafTransfer.Add (edge PortBatch.entry013945478.tree) 11 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry013945478.tree 11 false g13 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed013945478v11n1) (by decide)

theorem gap013945478v11n2 : Universal (LeafTransfer.Add (edge PortBatch.entry013945478.tree) 11 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry013945478.tree 11 false g20 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed013945478v11n2) (by decide)

theorem gap016043136v1n1 : Universal (LeafTransfer.Add (edge PortBatch.entry016043136.tree) 1 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry016043136.tree 1 false g50 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed016043136v1n1) (by decide)

theorem fixed016043136v3n2 : Universal (edge g61) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g61))).get ([a8] : List (PortOrder.Rule (edge g61))).get 34 17 (by decide) (by decide) (by decide)

theorem gap016043139v1n1 : Universal (LeafTransfer.Add (edge PortBatch.entry016043139.tree) 1 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry016043139.tree 1 false g78 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed016043139v1n1) (by decide)

theorem fixed016043139v3n2 : Universal (edge g82) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g82))).get ([a13] : List (PortOrder.Rule (edge g82))).get 34 17 (by decide) (by decide) (by decide)

def g84p3 : Rule (edge g84) :=
  labelled_rule g84 g1 g85 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 27 (by exact @boundg1) (by exact @boundg85) (by decide) (by decide)

def g103p3 : Rule (edge g103) :=
  labelled_rule g103 g1 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 23 (by exact @boundg1) (by exact @boundg110) (by decide) (by decide)

theorem gap117865175v3n2 : Universal (LeafTransfer.Add (edge PortBatch.entry117865175.tree) 3 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry117865175.tree 3 false g123 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed117865175v3n2) (by decide)

def g138p1 : Rule (edge g138) :=
  labelled_rule g138 g1 g139 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg1) (by exact @boundg139) (by decide) (by decide)

theorem boundg153 : Universal (edge g153) 20 :=
  by_window ([g153p6, g153p3] : List (Rule (edge g153))).get 20 0 10 (by decide) (by decide)

theorem boundg171 : Universal (edge g171) 22 :=
  combine_pieces g171 g172 g29 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 4 (by exact @boundg172) (by exact @boundg29) (by decide) (by decide)

theorem boundg179 : Universal (edge g179) 23 :=
  combine_pieces g179 g180 g29 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 4 (by exact @boundg180) (by exact @boundg29) (by decide) (by decide)

def g224p8 : Rule (edge g224) :=
  labelled_rule g224 g1 g227 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg1) (by exact @boundg227) (by decide) (by decide)

def g233p8 : Rule (edge g233) :=
  labelled_rule g233 g1 g237 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg1) (by exact @boundg237) (by decide) (by decide)

def g270p1 : Rule (edge g270) :=
  labelled_rule g270 g1 g271 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg1) (by exact @boundg271) (by decide) (by decide)

theorem boundg283 : Universal (edge g283) 20 :=
  combine_pieces g283 g284 g69 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 6 (by exact @boundg284) (by exact @boundg69) (by decide) (by decide)

theorem fixed206683162v0n1 : Universal (edge g299) 32 :=
  PortOrder.by_crossing ([g299p2] : List (Rule (edge g299))).get ([a52] : List (PortOrder.Rule (edge g299))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed206683162v0n2 : Universal (edge g310) 34 :=
  PortOrder.by_crossing ([g310p2] : List (Rule (edge g310))).get ([a53] : List (PortOrder.Rule (edge g310))).get 34 17 (by decide) (by decide) (by decide)

theorem gap206683162v2n2 : Universal (LeafTransfer.Add (edge PortBatch.entry206683162.tree) 2 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry206683162.tree 2 true g320 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed206683162v2n2) (by decide)

theorem boundg335 : Universal (edge g335) 18 :=
  combine_pieces g335 g336 g337 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9]).get
    16 8 (by exact @boundg336) (by exact @boundg337) (by decide) (by decide)

def g353p3 : Rule (edge g353) :=
  labelled_rule g353 g1 g354 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg1) (by exact @boundg354) (by decide) (by decide)

theorem fixed215010824v3n2 : Universal (edge g367) 34 :=
  ScoreSeed.by_scores ([g367p1, g367p0] : List (Rule (edge g367))).get 34 16 18 (by decide) middle24

noncomputable def a67 : PortOrder.Rule (edge g438) :=
  PortOrder.labelled g438 (PortOrder.four 0 14 2 0) (PortOrder.four 0 16 2 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g439 g23 g1) (PortOrder.four_bounds g1 g439 g23 g1 (by exact @boundg1) (by exact @boundg439) (by exact @boundg23) (by exact @boundg1))
    a67roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g438.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g439 g23 g1) p)) (a67roles e.1) (a67roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a73 : PortOrder.Rule (edge g459) :=
  PortOrder.labelled g459 (PortOrder.four 0 14 2 0) (PortOrder.four 0 16 2 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g460 g23 g1) (PortOrder.four_bounds g1 g460 g23 g1 (by exact @boundg1) (by exact @boundg460) (by exact @boundg23) (by exact @boundg1))
    a73roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g459.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g460 g23 g1) p)) (a73roles e.1) (a73roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem gap224619413v2n1 : Universal (LeafTransfer.Add (edge PortBatch.entry224619413.tree) 2 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry224619413.tree 2 true g461 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed224619413v2n1) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
