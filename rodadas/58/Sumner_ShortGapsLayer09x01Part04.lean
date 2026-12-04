import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer04x01
import Sumner_ShortGapsLayer05x01
import Sumner_ShortGapsLayer06x01
import Sumner_ShortGapsLayer08x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg635 : Universal (edge g635) 18 :=
  ScoreSeed.by_scores ([g635p2, g635p3, g635p1] : List (Rule (edge g635))).get 18 8 9 (by decide) (PortOrder.turn_middle (D:=edge g635) (E:=edge g637) (by decide) middle40 (by decide))

theorem fixed314128340v11n1 : Universal (edge g652) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g652))).get ([a122] : List (PortOrder.Rule (edge g652))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg656 : Universal (edge g656) 14 :=
  combine_pieces g656 g657 g29 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg657) (by exact @boundg29) (by decide) (by decide)

theorem gap314131412v1n1 : Universal (LeafTransfer.Add (edge PortBatch.entry314131412.tree) 1 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry314131412.tree 1 true g658 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314131412v1n1) (by decide)

theorem fixed314131412v1n2 : Universal (edge g661) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g661))).get ([a125] : List (PortOrder.Rule (edge g661))).get 34 17 (by decide) (by decide) (by decide)

theorem boundg666 : Universal (edge g666) 20 :=
  ScoreSeed.by_scores ([g666p2, g666p3, g666p1] : List (Rule (edge g666))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g666) (E:=edge g667) (by decide) middle42 (by decide))

theorem boundg684 : Universal (edge g684) 14 :=
  combine_pieces g684 g685 g29 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @boundg685) (by exact @boundg29) (by decide) (by decide)

theorem gap318015378v0n1 : Universal (LeafTransfer.Add (edge PortBatch.entry318015378.tree) 0 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry318015378.tree 0 true g689 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed318015378v0n1) (by decide)

noncomputable def a133 : PortOrder.Rule (edge g691) :=
  PortOrder.labelled g691 (PortOrder.four 0 12 4 0) (PortOrder.four 0 15 4 0) (PortOrder.four 0 15 16 0)
    (PortOrder.forests g1 g692 g305 g1) (PortOrder.four_bounds g1 g692 g305 g1 (by exact @boundg1) (by exact @boundg692) (by exact @boundg305) (by exact @boundg1))
    a133roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g691.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g692 g305 g1) p)) (a133roles e.1) (a133roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g693p0 : Rule (edge g693) :=
  labelled_rule g693 g694 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg694) (by exact @boundg1) (by decide) (by decide)

noncomputable def a135 : PortOrder.Rule (edge g703) :=
  PortOrder.labelled g703 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g704 g23 g1) (PortOrder.four_bounds g1 g704 g23 g1 (by exact @boundg1) (by exact @boundg704) (by exact @boundg23) (by exact @boundg1))
    a135roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g703.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g704 g23 g1) p)) (a135roles e.1) (a135roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed320113268v12n1 : Universal (edge g707) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g707))).get ([a137] : List (PortOrder.Rule (edge g707))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg710 : Universal (edge g710) 16 :=
  combine_pieces g710 g506 g43 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 6 (by exact @boundg506) (by exact @boundg43) (by decide) (by decide)

noncomputable def a139 : PortOrder.Rule (edge g711) :=
  PortOrder.labelled g711 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g712 g23 g1) (PortOrder.four_bounds g1 g712 g23 g1 (by exact @boundg1) (by exact @boundg712) (by exact @boundg23) (by exact @boundg1))
    a139roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g711.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g712 g23 g1) p)) (a139roles e.1) (a139roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed320113308v12n1 : Universal (edge g715) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g715))).get ([a141] : List (PortOrder.Rule (edge g715))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg718 : Universal (edge g718) 16 :=
  combine_pieces g718 g506 g69 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 6 (by exact @boundg506) (by exact @boundg69) (by decide) (by decide)

theorem boundg729 : Universal (edge g729) 15 :=
  LeafCertificates.relabel g729 g704 ([0, 5, 6, 7, 8, 9, 10, 11, 2, 1, 3, 4, 12]).get false (by decide) (by decide) (by exact @boundg704) (by decide)

noncomputable def a145 : PortOrder.Rule (edge g732) :=
  PortOrder.labelled g732 (PortOrder.four 0 13 0 2) (PortOrder.four 0 15 0 2) (PortOrder.four 0 15 0 15)
    (PortOrder.forests g1 g736 g1 g102) (PortOrder.four_bounds g1 g736 g1 g102 (by exact @boundg1) (by exact @boundg736) (by exact @boundg1) (by exact @boundg102))
    a145roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g732.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g736 g1 g102) p)) (a145roles e.1) (a145roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a146 : PortOrder.Rule (edge g737) :=
  PortOrder.labelled g737 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g736 g317 g1) (PortOrder.four_bounds g1 g736 g317 g1 (by exact @boundg1) (by exact @boundg736) (by exact @boundg317) (by exact @boundg1))
    a146roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g737.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g736 g317 g1) p)) (a146roles e.1) (a146roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
