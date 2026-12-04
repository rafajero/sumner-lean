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

theorem fixed125432669v1n1 : Universal (edge g293) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g293))).get ([a50] : List (PortOrder.Rule (edge g293))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed206679362v2n1 : Universal (edge g296) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g296))).get ([a51] : List (PortOrder.Rule (edge g296))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg303 : Universal (edge g303) 11 :=
  combine_pieces g303 g304 g305 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 4 (by exact @boundg304) (by exact @boundg305) (by decide) (by decide)

theorem boundg313 : Universal (edge g313) 12 :=
  combine_pieces g313 g314 g305 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 4 (by exact @boundg314) (by exact @boundg305) (by decide) (by decide)

theorem boundg319 : Universal (edge g319) 14 :=
  LeafCertificates.relabel g319 g267 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg267) (by decide)

noncomputable def a56 : PortOrder.Rule (edge g322) :=
  PortOrder.labelled g322 (PortOrder.four 0 11 4 0) (PortOrder.four 0 13 4 0) (PortOrder.four 0 13 15 0)
    (PortOrder.forests g1 g323 g309 g1) (PortOrder.four_bounds g1 g323 g309 g1 (by exact @boundg1) (by exact @boundg323) (by exact @boundg309) (by exact @boundg1))
    a56roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g322.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g323 g309 g1) p)) (a56roles e.1) (a56roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg325 : Universal (edge g325) 13 :=
  combine_pieces g325 g210 g326 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 7 (by exact @boundg210) (by exact @boundg326) (by decide) (by decide)

noncomputable def a58 : PortOrder.Rule (edge g327) :=
  PortOrder.labelled g327 (PortOrder.four 0 12 4 0) (PortOrder.four 0 14 4 0) (PortOrder.four 0 14 16 0)
    (PortOrder.forests g1 g328 g305 g1) (PortOrder.four_bounds g1 g328 g305 g1 (by exact @boundg1) (by exact @boundg328) (by exact @boundg305) (by exact @boundg1))
    a58roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g327.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g328 g305 g1) p)) (a58roles e.1) (a58roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g329p1 : Rule (edge g329) :=
  labelled_rule g329 g330 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg330) (by exact @boundg1) (by decide) (by decide)

theorem boundg342 : Universal (edge g342) 10 :=
  by_window ([g342p1, g342p4, g342p5] : List (Rule (edge g342))).get 10 0 5 (by decide) (by decide)

def g348p1 : Rule (edge g348) :=
  labelled_rule g348 g349 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg349) (by exact @boundg1) (by decide) (by decide)

theorem boundg356 : Universal (edge g356) 10 :=
  by_window ([g356p1, g356p4] : List (Rule (edge g356))).get 10 0 5 (by decide) (by decide)

def g359p1 : Rule (edge g359) :=
  labelled_rule g359 g360 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg360) (by exact @boundg1) (by decide) (by decide)

theorem boundg364 : Universal (edge g364) 16 :=
  by_window ([g364p2, g364p0] : List (Rule (edge g364))).get 16 8 0 (by decide) (by decide)

theorem boundg369 : Universal (edge g369) 11 :=
  combine_pieces g369 g370 g334 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6]).get
    11 4 (by exact @boundg370) (by exact @boundg334) (by decide) (by decide)

def g373p0 : Rule (edge g373) :=
  labelled_rule g373 g1 g381 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @boundg1) (by exact @boundg381) (by decide) (by decide)

theorem fixed215010824v10n2 : Universal (edge g385) 34 :=
  PortOrder.by_crossing ([g385p1] : List (Rule (edge g385))).get ([a59] : List (PortOrder.Rule (edge g385))).get 34 17 (by decide) (by decide) (by decide)

theorem boundg391 : Universal (edge g391) 12 :=
  by_window ([g391p2, g391p0] : List (Rule (edge g391))).get 12 0 6 (by decide) (by decide)

theorem fixed215011848v10n1 : Universal (edge g395) 32 :=
  PortOrder.by_crossing ([g395p1] : List (Rule (edge g395))).get ([a60, a61, a62] : List (PortOrder.Rule (edge g395))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg404 : Universal (edge g404) 18 :=
  ScoreSeed.by_scores ([g404p0, g404p5, g404p3] : List (Rule (edge g404))).get 18 7 9 (by decide) middle28

theorem boundg418 : Universal (edge g418) 15 :=
  combine_pieces g418 g419 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    15 6 (by exact @boundg419) (by exact @boundg43) (by decide) (by decide)

theorem fixed215330812v2n1 : Universal (edge g422) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g422))).get ([a64] : List (PortOrder.Rule (edge g422))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed215330812v2n2 : Universal (edge g428) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g428))).get ([a65] : List (PortOrder.Rule (edge g428))).get 34 17 (by decide) (by decide) (by decide)

theorem boundg435 : Universal (edge g435) 14 :=
  by_window ([g435p3, g435p1] : List (Rule (edge g435))).get 14 0 7 (by decide) (by decide)

theorem boundg442 : Universal (edge g442) 11 :=
  LeafCertificates.relabel g442 g370 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg370) (by decide)

theorem boundg444 : Universal (edge g444) 15 :=
  combine_pieces g444 g419 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    15 6 (by exact @boundg419) (by exact @boundg69) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
