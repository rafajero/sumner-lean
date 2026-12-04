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

theorem gap125393889v11n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125393889.tree) 11 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125393889.tree 11 false g201 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125393889v11n1) (by decide)

theorem gap125393898v2n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125393898.tree) 2 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125393898.tree 2 false g208 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125393898v2n1) (by decide)

theorem boundg228 : Universal (edge g228) 13 :=
  ScoreSeed.by_scores ([g228p0, g228p3, g228p2] : List (Rule (edge g228))).get 13 5 6 (by decide) middle17

def g233p0 : Rule (edge g233) :=
  labelled_rule g233 g235 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg235) (by exact @boundg1) (by decide) (by decide)

theorem boundg238 : Universal (edge g238) 14 :=
  by_window ([g238p3, g238p2] : List (Rule (edge g238))).get 14 0 7 (by decide) (by decide)

def g233p3 : Rule (edge g233) :=
  labelled_rule g233 g23 g239 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1]).get
    2 13 (by exact @boundg23) (by exact @boundg239) (by decide) (by decide)

theorem gap125394025v11n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125394025.tree) 11 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125394025.tree 11 false g248 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125394025v11n1) (by decide)

theorem fixed125432633v1n2 : Universal (edge g268) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g268))).get ([a46] : List (PortOrder.Rule (edge g268))).get 34 17 (by decide) (by decide) (by decide)

theorem boundg272 : Universal (edge g272) 20 :=
  by_window ([g272p1, g272p3] : List (Rule (edge g272))).get 20 0 10 (by decide) (by decide)

def g284p3 : Rule (edge g284) :=
  labelled_rule g284 g1 g285 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg1) (by exact @boundg285) (by decide) (by decide)

theorem boundg300 : Universal (edge g300) 20 :=
  combine_pieces g300 g301 g43 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 6 (by exact @boundg301) (by exact @boundg43) (by decide) (by decide)

theorem boundg311 : Universal (edge g311) 20 :=
  combine_pieces g311 g312 g43 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 6 (by exact @boundg312) (by exact @boundg43) (by decide) (by decide)

theorem gap206683162v2n1 : Universal (LeafTransfer.Add (edge PortBatch.entry206683162.tree) 2 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry206683162.tree 2 true g318 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed206683162v2n1) (by decide)

noncomputable def a55 : PortOrder.Rule (edge g320) :=
  PortOrder.labelled g320 (PortOrder.four 0 12 4 0) (PortOrder.four 0 15 4 0) (PortOrder.four 0 15 16 0)
    (PortOrder.forests g1 g321 g309 g1) (PortOrder.four_bounds g1 g321 g309 g1 (by exact @boundg1) (by exact @boundg321) (by exact @boundg309) (by exact @boundg1))
    a55roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g320.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g321 g309 g1) p)) (a55roles e.1) (a55roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem gap214468140v12n1 : Universal (LeafTransfer.Add (edge PortBatch.entry214468140.tree) 12 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry214468140.tree 12 false g324 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed214468140v12n1) (by decide)

def g336p3 : Rule (edge g336) :=
  labelled_rule g336 g1 g339 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 14 (by exact @boundg1) (by exact @boundg339) (by decide) (by decide)

def g354p3 : Rule (edge g354) :=
  labelled_rule g354 g1 g355 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg1) (by exact @boundg355) (by decide) (by decide)

theorem fixed215010824v3n1 : Universal (edge g359) 32 :=
  ScoreSeed.by_scores ([g359p1, g359p0] : List (Rule (edge g359))).get 32 15 17 (by decide) middle23

theorem boundg371 : Universal (edge g371) 19 :=
  combine_pieces g371 g372 g337 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10]).get
    16 8 (by exact @boundg372) (by exact @boundg337) (by decide) (by decide)

theorem fixed215010824v11n1 : Universal (edge g389) 32 :=
  ScoreSeed.by_scores ([g389p1, g389p0] : List (Rule (edge g389))).get 32 15 17 (by decide) middle26

theorem fixed215011848v11n1 : Universal (edge g400) 32 :=
  ScoreSeed.by_scores ([g400p1, g400p2] : List (Rule (edge g400))).get 32 15 17 (by decide) middle27

theorem gap215330812v0n1 : Universal (LeafTransfer.Add (edge PortBatch.entry215330812.tree) 0 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry215330812.tree 0 true g417 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215330812v0n1) (by decide)

theorem fixed215330812v3n1 : Universal (edge g433) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g433))).get ([a66] : List (PortOrder.Rule (edge g433))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg440 : Universal (edge g440) 14 :=
  by_window ([g440p3, g440p1] : List (Rule (edge g440))).get 14 0 7 (by decide) (by decide)

theorem gap215330815v0n1 : Universal (LeafTransfer.Add (edge PortBatch.entry215330815.tree) 0 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry215330815.tree 0 true g443 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215330815v0n1) (by decide)

theorem fixed215330815v0n2 : Universal (edge g445) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g445))).get ([a69] : List (PortOrder.Rule (edge g445))).get 34 17 (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
