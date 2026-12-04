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

theorem fixed320113304v12n2 : Universal (edge g713) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g713))).get ([a140] : List (PortOrder.Rule (edge g713))).get 34 17 (by decide) (by decide) (by decide)

noncomputable def a144 : PortOrder.Rule (edge g730) :=
  PortOrder.labelled g730 (PortOrder.four 0 14 2 0) (PortOrder.four 0 16 2 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g731 g317 g1) (PortOrder.four_bounds g1 g731 g317 g1 (by exact @boundg1) (by exact @boundg731) (by exact @boundg317) (by exact @boundg1))
    a144roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g730.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g731 g317 g1) p)) (a144roles e.1) (a144roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem gap326495960v5n2 : Universal (LeafTransfer.Add (edge PortBatch.entry326495960.tree) 5 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry326495960.tree 5 false g738 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed326495960v5n2) (by decide)

theorem gap327143148v2n1 : Universal (LeafTransfer.Add (edge PortBatch.entry327143148.tree) 2 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry327143148.tree 2 false g742 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed327143148v2n1) (by decide)

theorem boundg745 : Universal (edge g745) 14 :=
  LeafCertificates.relabel g745 g687 ([5, 6, 7, 8, 9, 0, 1, 10, 2, 3, 4, 11, 12]).get false (by decide) (by decide) (by exact @boundg687) (by decide)

theorem gap327143148v9n1 : Universal (LeafTransfer.Add (edge PortBatch.entry327143148.tree) 9 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry327143148.tree 9 true g742 (Sum.elim ([1, 0, 9, 10, 11, 12, 13, 14, 15, 2, 3, 4, 5, 6, 7, 8]).get ([16]).get) true
    (by decide) (by decide) (by decide) (by exact @fixed327143148v2n1) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
