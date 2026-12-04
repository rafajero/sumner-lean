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

theorem fixed125393889v7n1 : Universal (edge g188) 32 :=
  by_window ([g188p6] : List (Rule (edge g188))).get 32 0 16 (by decide) (by decide)

def g195p0 : Rule (edge g195) :=
  labelled_rule g195 g196 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg196) (by exact @boundg1) (by decide) (by decide)

theorem boundg202 : Universal (edge g202) 13 :=
  combine_pieces g202 g131 g203 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg131) (by exact @boundg203) (by decide) (by decide)

theorem fixed125393889v11n2 : Universal (edge g205) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g205))).get ([a33] : List (PortOrder.Rule (edge g205))).get 34 17 (by decide) (by decide) (by decide)

theorem boundg209 : Universal (edge g209) 13 :=
  combine_pieces g209 g210 g199 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5]).get
    8 7 (by exact @boundg210) (by exact @boundg199) (by decide) (by decide)

noncomputable def a35 : PortOrder.Rule (edge g211) :=
  PortOrder.labelled g211 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g193 g212 g1) (PortOrder.four_bounds g1 g193 g212 g1 (by exact @boundg1) (by exact @boundg193) (by exact @boundg212) (by exact @boundg1))
    a35roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g211.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g193 g212 g1) p)) (a35roles e.1) (a35roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed125393898v7n1 : Universal (edge g214) 32 :=
  by_window ([g214p6] : List (Rule (edge g214))).get 32 0 16 (by decide) (by decide)

def g217p0 : Rule (edge g217) :=
  labelled_rule g217 g218 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg218) (by exact @boundg1) (by decide) (by decide)

def g224p0 : Rule (edge g224) :=
  labelled_rule g224 g225 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @boundg225) (by exact @boundg1) (by decide) (by decide)

def g228p3 : Rule (edge g228) :=
  labelled_rule g228 g6 g229 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg6) (by exact @boundg229) (by decide) (by decide)

def g238p3 : Rule (edge g238) :=
  labelled_rule g238 g23 g229 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg23) (by exact @boundg229) (by decide) (by decide)

theorem fixed125394025v7n1 : Universal (edge g241) 32 :=
  by_window ([g241p6] : List (Rule (edge g241))).get 32 0 16 (by decide) (by decide)

theorem fixed125394025v7n2 : Universal (edge g245) 34 :=
  PortOrder.by_crossing ([g245p0] : List (Rule (edge g245))).get ([a39] : List (PortOrder.Rule (edge g245))).get 34 17 (by decide) (by decide) (by decide)

theorem boundg249 : Universal (edge g249) 13 :=
  combine_pieces g249 g148 g203 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    7 8 (by exact @boundg148) (by exact @boundg203) (by decide) (by decide)

theorem fixed125394025v11n2 : Universal (edge g250) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g250))).get ([a41] : List (PortOrder.Rule (edge g250))).get 34 17 (by decide) (by decide) (by decide)

theorem fixed125394034v7n1 : Universal (edge g252) 32 :=
  by_window ([g252p6] : List (Rule (edge g252))).get 32 0 16 (by decide) (by decide)

theorem fixed125394034v7n2 : Universal (edge g254) 34 :=
  PortOrder.by_crossing ([g254p0] : List (Rule (edge g254))).get ([a42] : List (PortOrder.Rule (edge g254))).get 34 17 (by decide) (by decide) (by decide)

theorem gap125394296v7n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125394296.tree) 7 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125394296.tree 7 true g256 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125394296v7n1) (by decide)

theorem gap125394296v12n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125394296.tree) 12 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125394296.tree 12 true g256 (Sum.elim ([0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 6, 7, 8, 9, 10]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125394296v7n1) (by decide)

theorem fixed125394297v7n1 : Universal (edge g258) 32 :=
  by_window ([g258p6] : List (Rule (edge g258))).get 32 0 16 (by decide) (by decide)

theorem fixed125394297v12n1 : Universal (edge g261) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g261))).get ([a44] : List (PortOrder.Rule (edge g261))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed125394306v7n1 : Universal (edge g264) 32 :=
  by_window ([g264p6] : List (Rule (edge g264))).get 32 0 16 (by decide) (by decide)

noncomputable def a45 : PortOrder.Rule (edge g266) :=
  PortOrder.labelled g266 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g9 g267 g1) (PortOrder.four_bounds g1 g9 g267 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg267) (by exact @boundg1))
    a45roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g266.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g267 g1) p)) (a45roles e.1) (a45roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg277 : Universal (edge g277) 16 :=
  ScoreSeed.by_scores ([g277p0, g277p4] : List (Rule (edge g277))).get 16 7 8 (by decide) middle19

def g286p0 : Rule (edge g286) :=
  labelled_rule g286 g287 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg287) (by exact @boundg1) (by decide) (by decide)

theorem fixed125432633v11n1 : Universal (edge g290) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g290))).get ([a49] : List (PortOrder.Rule (edge g290))).get 32 16 (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
