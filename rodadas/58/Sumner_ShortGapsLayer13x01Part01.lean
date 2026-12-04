import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer04x01
import Sumner_ShortGapsLayer12x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem fixed124415537v11n1 : Universal (edge g151) 32 :=
  PortOrder.by_crossing ([g151p1] : List (Rule (edge g151))).get ([a26] : List (PortOrder.Rule (edge g151))).get 32 16 (by decide) (by decide) (by decide)

theorem gap125393888v6n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125393888.tree) 6 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125393888.tree 6 false g170 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125393888v6n1) (by decide)

theorem gap125393888v6n2 : Universal (LeafTransfer.Add (edge PortBatch.entry125393888.tree) 6 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry125393888.tree 6 false g178 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125393888v6n2) (by decide)

theorem gap125393888v11n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125393888.tree) 11 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125393888.tree 11 false g170 (Sum.elim ([0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 6, 7, 8, 9, 10]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125393888v6n1) (by decide)

theorem gap125393888v11n2 : Universal (LeafTransfer.Add (edge PortBatch.entry125393888.tree) 11 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry125393888.tree 11 false g178 (Sum.elim ([0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 6, 7, 8, 9, 10]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125393888v6n2) (by decide)

def g222p3 : Rule (edge g222) :=
  labelled_rule g222 g1 g223 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg1) (by exact @boundg223) (by decide) (by decide)

def g231p3 : Rule (edge g231) :=
  labelled_rule g231 g1 g232 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg1) (by exact @boundg232) (by decide) (by decide)

theorem gap125432633v6n2 : Universal (LeafTransfer.Add (edge PortBatch.entry125432633.tree) 6 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry125432633.tree 6 false g282 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125432633v6n2) (by decide)

theorem gap215010824v2n1 : Universal (LeafTransfer.Add (edge PortBatch.entry215010824.tree) 2 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry215010824.tree 2 false g329 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215010824v2n1) (by decide)

def g348p0 : Rule (edge g348) :=
  labelled_rule g348 g1 g352 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg1) (by exact @boundg352) (by decide) (by decide)

theorem gap224619413v2n2 : Universal (LeafTransfer.Add (edge PortBatch.entry224619413.tree) 2 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry224619413.tree 2 true g467 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed224619413v2n2) (by decide)

theorem gap224619416v2n2 : Universal (LeafTransfer.Add (edge PortBatch.entry224619416.tree) 2 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry224619416.tree 2 true g475 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed224619416v2n2) (by decide)

theorem gap224681309v2n2 : Universal (LeafTransfer.Add (edge PortBatch.entry224681309.tree) 2 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry224681309.tree 2 true g482 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed224681309v2n2) (by decide)

theorem fixed224681313v2n2 : Universal (edge g497) 34 :=
  PortOrder.by_crossing ([g497p0] : List (Rule (edge g497))).get ([a83] : List (PortOrder.Rule (edge g497))).get 34 17 (by decide) (by decide) (by decide)

theorem gap303733016v4n2 : Universal (LeafTransfer.Add (edge PortBatch.entry303733016.tree) 4 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry303733016.tree 4 false g540 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed303733016v4n2) (by decide)

theorem gap303733019v4n2 : Universal (LeafTransfer.Add (edge PortBatch.entry303733019.tree) 4 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry303733019.tree 4 false g553 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed303733019v4n2) (by decide)

theorem gap313775104v3n2 : Universal (LeafTransfer.Add (edge PortBatch.entry313775104.tree) 3 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry313775104.tree 3 true g585 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed313775104v3n2) (by decide)

theorem gap313775104v7n2 : Universal (LeafTransfer.Add (edge PortBatch.entry313775104.tree) 7 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry313775104.tree 7 true g585 (Sum.elim ([0, 1, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed313775104v3n2) (by decide)

theorem fixed314065084v3n2 : Universal (edge g609) 34 :=
  PortOrder.by_crossing ([g609p1] : List (Rule (edge g609))).get ([a112] : List (PortOrder.Rule (edge g609))).get 34 17 (by decide) (by decide) (by decide)

theorem fixed314065084v12n2 : Universal (edge g621) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g621))).get ([a116] : List (PortOrder.Rule (edge g621))).get 34 17 (by decide) (by decide) (by decide)

theorem gap314128340v3n1 : Universal (LeafTransfer.Add (edge PortBatch.entry314128340.tree) 3 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry314128340.tree 3 true g633 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314128340v3n1) (by decide)

theorem boundg646 : Universal (edge g646) 18 :=
  combine_pieces g646 g647 g636 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11]).get
    18 6 (by exact @boundg647) (by exact @boundg636) (by decide) (by decide)

theorem gap314131412v3n1 : Universal (LeafTransfer.Add (edge PortBatch.entry314131412.tree) 3 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry314131412.tree 3 true g664 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314131412v3n1) (by decide)

theorem gap314131412v3n2 : Universal (LeafTransfer.Add (edge PortBatch.entry314131412.tree) 3 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry314131412.tree 3 true g675 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314131412v3n2) (by decide)

noncomputable def a131 : PortOrder.Rule (edge g686) :=
  PortOrder.labelled g686 (PortOrder.four 0 13 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 16 0)
    (PortOrder.forests g1 g687 g49 g1) (PortOrder.four_bounds g1 g687 g49 g1 (by exact @boundg1) (by exact @boundg687) (by exact @boundg49) (by exact @boundg1))
    a131roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g686.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g687 g49 g1) p)) (a131roles e.1) (a131roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed320113264v12n2 : Universal (edge g705) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g705))).get ([a136] : List (PortOrder.Rule (edge g705))).get 34 17 (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
