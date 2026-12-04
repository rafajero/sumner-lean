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

theorem gap125393889v7n2 : Universal (LeafTransfer.Add (edge PortBatch.entry125393889.tree) 7 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry125393889.tree 7 true g195 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125393889v7n2) (by decide)

theorem fixed125393889v11n1 : Universal (edge g201) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g201))).get ([a32] : List (PortOrder.Rule (edge g201))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed125393898v2n1 : Universal (edge g208) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g208))).get ([a34] : List (PortOrder.Rule (edge g208))).get 32 16 (by decide) (by decide) (by decide)

theorem gap125393898v2n2 : Universal (LeafTransfer.Add (edge PortBatch.entry125393898.tree) 2 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry125393898.tree 2 false g211 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125393898v2n2) (by decide)

theorem gap125393898v7n2 : Universal (LeafTransfer.Add (edge PortBatch.entry125393898.tree) 7 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry125393898.tree 7 true g217 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125393898v7n2) (by decide)

theorem gap125393898v12n2 : Universal (LeafTransfer.Add (edge PortBatch.entry125393898.tree) 12 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry125393898.tree 12 true g217 (Sum.elim ([0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 6, 7, 8, 9, 10]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125393898v7n2) (by decide)

def g228p2 : Rule (edge g228) :=
  labelled_rule g228 g1 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 12 (by exact @boundg1) (by exact @boundg15) (by decide) (by decide)

theorem boundg235 : Universal (edge g235) 14 :=
  combine_pieces g235 g89 g236 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 7, .inr 8]).get
    8 9 (by exact @boundg89) (by exact @boundg236) (by decide) (by decide)

def g238p2 : Rule (edge g238) :=
  labelled_rule g238 g1 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg1) (by exact @boundg22) (by decide) (by decide)

theorem boundg239 : Universal (edge g239) 13 :=
  combine_pieces g239 g240 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 4 (by exact @boundg240) (by exact @boundg9) (by decide) (by decide)

theorem fixed125394025v11n1 : Universal (edge g248) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g248))).get ([a40] : List (PortOrder.Rule (edge g248))).get 32 16 (by decide) (by decide) (by decide)

theorem gap125432633v1n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125432633.tree) 1 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125432633.tree 1 false g266 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125432633v1n1) (by decide)

noncomputable def a46 : PortOrder.Rule (edge g268) :=
  PortOrder.labelled g268 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests g1 g9 g269 g1) (PortOrder.four_bounds g1 g9 g269 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg269) (by exact @boundg1))
    a46roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g268.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g269 g1) p)) (a46roles e.1) (a46roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g272p3 : Rule (edge g272) :=
  labelled_rule g272 g1 g276 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg1) (by exact @boundg276) (by decide) (by decide)

theorem boundg285 : Universal (edge g285) 18 :=
  combine_pieces g285 g286 g6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 1 (by exact @boundg286) (by exact @boundg6) (by decide) (by decide)

theorem boundg301 : Universal (edge g301) 20 :=
  by_window ([g301p0, g301p2] : List (Rule (edge g301))).get 20 10 0 (by decide) (by decide)

theorem boundg312 : Universal (edge g312) 20 :=
  by_window ([g312p0, g312p2] : List (Rule (edge g312))).get 20 10 0 (by decide) (by decide)

theorem fixed206683162v2n1 : Universal (edge g318) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g318))).get ([a54] : List (PortOrder.Rule (edge g318))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg321 : Universal (edge g321) 15 :=
  LeafCertificates.relabel g321 g269 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @boundg269) (by decide)

theorem gap206683162v7n1 : Universal (LeafTransfer.Add (edge PortBatch.entry206683162.tree) 7 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry206683162.tree 7 true g322 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed206683162v7n1) (by decide)

theorem fixed214468140v12n1 : Universal (edge g324) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g324))).get ([a57] : List (PortOrder.Rule (edge g324))).get 32 16 (by decide) (by decide) (by decide)

theorem gap214468140v12n2 : Universal (LeafTransfer.Add (edge PortBatch.entry214468140.tree) 12 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry214468140.tree 12 false g327 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed214468140v12n2) (by decide)

theorem boundg339 : Universal (edge g339) 14 :=
  by_window ([g339p1, g339p3] : List (Rule (edge g339))).get 14 0 7 (by decide) (by decide)

theorem boundg355 : Universal (edge g355) 12 :=
  by_window ([g355p1, g355p3] : List (Rule (edge g355))).get 12 0 6 (by decide) (by decide)

def g359p0 : Rule (edge g359) :=
  labelled_rule g359 g1 g363 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg363) (by decide) (by decide)

def g367p1 : Rule (edge g367) :=
  labelled_rule g367 g368 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg368) (by exact @boundg1) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
