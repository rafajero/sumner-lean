import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer05x01
import Sumner_ShortGapsLayer06x01
import Sumner_ShortGapsLayer08x01
import Sumner_ShortGapsLayer10x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem gap326495956v5n1 : Universal (LeafTransfer.Add (edge PortBatch.entry326495956.tree) 5 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry326495956.tree 5 false g732 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed326495956v5n1) (by decide)

theorem gap326495956v12n1 : Universal (LeafTransfer.Add (edge PortBatch.entry326495956.tree) 12 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry326495956.tree 12 true g732 (Sum.elim ([1, 0, 9, 10, 11, 12, 13, 14, 15, 2, 3, 4, 5, 6, 7, 8]).get ([16]).get) true
    (by decide) (by decide) (by decide) (by exact @fixed326495956v5n1) (by decide)

theorem gap326495960v5n1 : Universal (LeafTransfer.Add (edge PortBatch.entry326495960.tree) 5 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry326495960.tree 5 false g737 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed326495960v5n1) (by decide)

noncomputable def a147 : PortOrder.Rule (edge g738) :=
  PortOrder.labelled g738 (PortOrder.four 0 14 2 0) (PortOrder.four 0 16 2 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g739 g317 g1) (PortOrder.four_bounds g1 g739 g317 g1 (by exact @boundg1) (by exact @boundg739) (by exact @boundg317) (by exact @boundg1))
    a147roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g738.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g739 g317 g1) p)) (a147roles e.1) (a147roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a149 : PortOrder.Rule (edge g742) :=
  PortOrder.labelled g742 (PortOrder.four 0 12 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 15 0)
    (PortOrder.forests g1 g743 g49 g1) (PortOrder.four_bounds g1 g743 g49 g1 (by exact @boundg1) (by exact @boundg743) (by exact @boundg49) (by exact @boundg1))
    a149roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g742.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g743 g49 g1) p)) (a149roles e.1) (a149roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
