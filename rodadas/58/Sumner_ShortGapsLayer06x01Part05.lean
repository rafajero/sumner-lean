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

theorem boundg597 : Universal (edge g597) 15 :=
  LeafCertificates.relabel g597 g521 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg521) (by decide)

theorem boundg599 : Universal (edge g599) 15 :=
  combine_pieces g599 g600 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 4 (by exact @boundg600) (by exact @boundg5) (by decide) (by decide)

theorem gap314065084v1n2 : Universal (LeafTransfer.Add (edge PortBatch.entry314065084.tree) 1 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry314065084.tree 1 false g601 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314065084v1n2) (by decide)

theorem boundg614 : Universal (edge g614) 14 :=
  LeafCertificates.relabel g614 g527 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg527) (by decide)

theorem boundg617 : Universal (edge g617) 15 :=
  LeafCertificates.relabel g617 g533 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg533) (by decide)

theorem boundg629 : Universal (edge g629) 15 :=
  LeafCertificates.relabel g629 g42 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg42) (by decide)

theorem boundg632 : Universal (edge g632) 16 :=
  LeafCertificates.relabel g632 g72 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg72) (by decide)

theorem boundg654 : Universal (edge g654) 14 :=
  LeafCertificates.relabel g654 g57 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg57) (by decide)

theorem boundg659 : Universal (edge g659) 15 :=
  combine_pieces g659 g660 g29 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 4 (by exact @boundg660) (by exact @boundg29) (by decide) (by decide)

theorem boundg663 : Universal (edge g663) 16 :=
  LeafCertificates.relabel g663 g447 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg447) (by decide)

theorem gap314131412v10n1 : Universal (LeafTransfer.Add (edge PortBatch.entry314131412.tree) 10 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry314131412.tree 10 true g677 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314131412v10n1) (by decide)

theorem gap314131412v10n2 : Universal (LeafTransfer.Add (edge PortBatch.entry314131412.tree) 10 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry314131412.tree 10 true g680 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314131412v10n2) (by decide)

theorem boundg690 : Universal (edge g690) 14 :=
  LeafCertificates.relabel g690 g319 ([0, 5, 6, 7, 8, 9, 1, 2, 3, 4, 10]).get false (by decide) (by decide) (by exact @boundg319) (by decide)

def g695p3 : Rule (edge g695) :=
  labelled_rule g695 g698 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 0 (by exact @boundg698) (by exact @boundg1) (by decide) (by decide)

theorem gap324186650v13n1 : Universal (LeafTransfer.Add (edge PortBatch.entry324186650.tree) 13 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry324186650.tree 13 true g719 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed324186650v13n1) (by decide)

theorem gap324186650v13n2 : Universal (LeafTransfer.Add (edge PortBatch.entry324186650.tree) 13 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry324186650.tree 13 true g725 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed324186650v13n2) (by decide)

theorem gap326495960v12n1 : Universal (LeafTransfer.Add (edge PortBatch.entry326495960.tree) 12 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry326495960.tree 12 true g740 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed326495960v12n1) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
