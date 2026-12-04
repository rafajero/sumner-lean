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

theorem boundg269 : Universal (edge g269) 15 :=
  LeafCertificates.relabel g269 g135 ([0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]).get false (by decide) (by decide) (by exact @boundg135) (by decide)

theorem boundg276 : Universal (edge g276) 16 :=
  combine_pieces g276 g277 g6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 1 (by exact @boundg277) (by exact @boundg6) (by decide) (by decide)

theorem boundg286 : Universal (edge g286) 18 :=
  ScoreSeed.by_scores ([g286p0, g286p4] : List (Rule (edge g286))).get 18 8 9 (by decide) middle20

theorem gap125432633v11n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125432633.tree) 11 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125432633.tree 11 false g290 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125432633v11n1) (by decide)

theorem gap125432669v1n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125432669.tree) 1 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125432669.tree 1 false g293 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125432669v1n1) (by decide)

theorem gap206679362v2n1 : Universal (LeafTransfer.Add (edge PortBatch.entry206679362.tree) 2 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry206679362.tree 2 false g296 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed206679362v2n1) (by decide)

def g301p2 : Rule (edge g301) :=
  labelled_rule g301 g303 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg303) (by exact @boundg1) (by decide) (by decide)

def g312p2 : Rule (edge g312) :=
  labelled_rule g312 g313 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg313) (by exact @boundg1) (by decide) (by decide)

noncomputable def a54 : PortOrder.Rule (edge g318) :=
  PortOrder.labelled g318 (PortOrder.four 0 11 4 0) (PortOrder.four 0 14 4 0) (PortOrder.four 0 14 15 0)
    (PortOrder.forests g1 g319 g309 g1) (PortOrder.four_bounds g1 g319 g309 g1 (by exact @boundg1) (by exact @boundg319) (by exact @boundg309) (by exact @boundg1))
    a54roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g318.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g319 g309 g1) p)) (a54roles e.1) (a54roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed206683162v7n1 : Universal (edge g322) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g322))).get ([a56] : List (PortOrder.Rule (edge g322))).get 32 16 (by decide) (by decide) (by decide)

noncomputable def a57 : PortOrder.Rule (edge g324) :=
  PortOrder.labelled g324 (PortOrder.four 0 11 4 0) (PortOrder.four 0 13 4 0) (PortOrder.four 0 13 15 0)
    (PortOrder.forests g1 g325 g305 g1) (PortOrder.four_bounds g1 g325 g305 g1 (by exact @boundg1) (by exact @boundg325) (by exact @boundg305) (by exact @boundg1))
    a57roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g324.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g325 g305 g1) p)) (a57roles e.1) (a57roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed214468140v12n2 : Universal (edge g327) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g327))).get ([a58] : List (PortOrder.Rule (edge g327))).get 34 17 (by decide) (by decide) (by decide)

def g339p3 : Rule (edge g339) :=
  labelled_rule g339 g1 g342 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg342) (by decide) (by decide)

def g355p3 : Rule (edge g355) :=
  labelled_rule g355 g1 g356 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg356) (by decide) (by decide)

theorem boundg363 : Universal (edge g363) 18 :=
  combine_pieces g363 g364 g337 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9]).get
    16 8 (by exact @boundg364) (by exact @boundg337) (by decide) (by decide)

theorem boundg368 : Universal (edge g368) 18 :=
  combine_pieces g368 g331 g369 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    12 11 (by exact @boundg331) (by exact @boundg369) (by decide) (by decide)

def g372p0 : Rule (edge g372) :=
  labelled_rule g372 g369 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg369) (by exact @boundg1) (by decide) (by decide)

theorem fixed215010824v10n1 : Universal (edge g373) 32 :=
  ScoreSeed.by_scores ([g373p1, g373p0] : List (Rule (edge g373))).get 32 15 18 (by decide) middle25

theorem gap215010824v10n2 : Universal (LeafTransfer.Add (edge PortBatch.entry215010824.tree) 10 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry215010824.tree 10 true g385 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215010824v10n2) (by decide)

theorem boundg390 : Universal (edge g390) 17 :=
  combine_pieces g390 g391 g376 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 9 (by exact @boundg391) (by exact @boundg376) (by decide) (by decide)

theorem gap215011848v10n1 : Universal (LeafTransfer.Add (edge PortBatch.entry215011848.tree) 10 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry215011848.tree 10 true g395 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215011848v10n1) (by decide)

theorem boundg403 : Universal (edge g403) 18 :=
  combine_pieces g403 g404 g398 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @boundg404) (by exact @boundg398) (by decide) (by decide)

noncomputable def a63 : PortOrder.Rule (edge g417) :=
  PortOrder.labelled g417 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g418 g23 g1) (PortOrder.four_bounds g1 g418 g23 g1 (by exact @boundg1) (by exact @boundg418) (by exact @boundg23) (by exact @boundg1))
    a63roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g417.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g418 g23 g1) p)) (a63roles e.1) (a63roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem gap215330812v2n1 : Universal (LeafTransfer.Add (edge PortBatch.entry215330812.tree) 2 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry215330812.tree 2 true g422 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215330812v2n1) (by decide)

theorem gap215330812v2n2 : Universal (LeafTransfer.Add (edge PortBatch.entry215330812.tree) 2 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry215330812.tree 2 true g428 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215330812v2n2) (by decide)

theorem boundg434 : Universal (edge g434) 15 :=
  combine_pieces g434 g435 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    14 6 (by exact @boundg435) (by exact @boundg43) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
