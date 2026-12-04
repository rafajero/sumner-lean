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

theorem gap124415561v2n2 : Universal (LeafTransfer.Add (edge PortBatch.entry124415561.tree) 2 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry124415561.tree 2 true g167 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed124415561v2n2) (by decide)

theorem boundg182 : Universal (edge g182) 8 :=
  combine_pieces g182 g183 g6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg183) (by exact @boundg6) (by decide) (by decide)

theorem gap125393889v7n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125393889.tree) 7 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125393889.tree 7 true g188 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125393889v7n1) (by decide)

theorem fixed125393889v7n2 : Universal (edge g195) 34 :=
  PortOrder.by_crossing ([g195p0] : List (Rule (edge g195))).get ([a31] : List (PortOrder.Rule (edge g195))).get 34 17 (by decide) (by decide) (by decide)

noncomputable def a32 : PortOrder.Rule (edge g201) :=
  PortOrder.labelled g201 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g9 g202 g1) (PortOrder.four_bounds g1 g9 g202 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg202) (by exact @boundg1))
    a32roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g201.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g202 g1) p)) (a32roles e.1) (a32roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem gap125393889v11n2 : Universal (LeafTransfer.Add (edge PortBatch.entry125393889.tree) 11 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry125393889.tree 11 false g205 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125393889v11n2) (by decide)

noncomputable def a34 : PortOrder.Rule (edge g208) :=
  PortOrder.labelled g208 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g193 g209 g1) (PortOrder.four_bounds g1 g193 g209 g1 (by exact @boundg1) (by exact @boundg193) (by exact @boundg209) (by exact @boundg1))
    a34roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g208.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g193 g209 g1) p)) (a34roles e.1) (a34roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed125393898v2n2 : Universal (edge g211) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g211))).get ([a35] : List (PortOrder.Rule (edge g211))).get 34 17 (by decide) (by decide) (by decide)

theorem gap125393898v7n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125393898.tree) 7 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125393898.tree 7 true g214 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125393898v7n1) (by decide)

theorem fixed125393898v7n2 : Universal (edge g217) 34 :=
  PortOrder.by_crossing ([g217p0] : List (Rule (edge g217))).get ([a36] : List (PortOrder.Rule (edge g217))).get 34 17 (by decide) (by decide) (by decide)

theorem gap125393898v12n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125393898.tree) 12 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125393898.tree 12 true g214 (Sum.elim ([0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 6, 7, 8, 9, 10]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125393898v7n1) (by decide)

theorem boundg236 : Universal (edge g236) 9 :=
  combine_pieces g236 g183 g102 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg183) (by exact @boundg102) (by decide) (by decide)

theorem boundg240 : Universal (edge g240) 13 :=
  LeafCertificates.relabel g240 g4 ([0, 1, 7, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg4) (by decide)

theorem gap125394025v7n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125394025.tree) 7 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125394025.tree 7 true g241 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125394025v7n1) (by decide)

theorem gap125394025v7n2 : Universal (LeafTransfer.Add (edge PortBatch.entry125394025.tree) 7 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry125394025.tree 7 true g245 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125394025v7n2) (by decide)

noncomputable def a40 : PortOrder.Rule (edge g248) :=
  PortOrder.labelled g248 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g9 g249 g1) (PortOrder.four_bounds g1 g9 g249 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg249) (by exact @boundg1))
    a40roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g248.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g249 g1) p)) (a40roles e.1) (a40roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem gap125394025v11n2 : Universal (LeafTransfer.Add (edge PortBatch.entry125394025.tree) 11 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry125394025.tree 11 false g250 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125394025v11n2) (by decide)

theorem gap125394034v7n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125394034.tree) 7 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125394034.tree 7 true g252 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125394034v7n1) (by decide)

theorem gap125394034v7n2 : Universal (LeafTransfer.Add (edge PortBatch.entry125394034.tree) 7 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry125394034.tree 7 true g254 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125394034v7n2) (by decide)

theorem gap125394034v12n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125394034.tree) 12 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125394034.tree 12 true g252 (Sum.elim ([0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 6, 7, 8, 9, 10]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125394034v7n1) (by decide)

theorem gap125394034v12n2 : Universal (LeafTransfer.Add (edge PortBatch.entry125394034.tree) 12 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry125394034.tree 12 true g254 (Sum.elim ([0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 6, 7, 8, 9, 10]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125394034v7n2) (by decide)

theorem gap125394297v7n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125394297.tree) 7 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125394297.tree 7 true g258 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125394297v7n1) (by decide)

theorem gap125394297v12n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125394297.tree) 12 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125394297.tree 12 true g261 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125394297v12n1) (by decide)

theorem gap125394306v7n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125394306.tree) 7 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125394306.tree 7 true g264 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125394306v7n1) (by decide)

theorem gap125394306v12n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125394306.tree) 12 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125394306.tree 12 true g264 (Sum.elim ([0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 6, 7, 8, 9, 10]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125394306v7n1) (by decide)

theorem fixed125432633v1n1 : Universal (edge g266) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g266))).get ([a45] : List (PortOrder.Rule (edge g266))).get 32 16 (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
